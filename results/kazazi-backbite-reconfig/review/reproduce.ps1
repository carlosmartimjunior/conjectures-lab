param([string]$WorkDir = (Join-Path $env:TEMP 'kazazi-independent-review'), [switch]$Historical, [switch]$Lean)
$ErrorActionPreference = 'Stop'
$repo = Split-Path $PSScriptRoot
$null = New-Item -ItemType Directory -Force $WorkDir
$WorkDir = (Resolve-Path $WorkDir).Path
$metrics = [System.Collections.Generic.List[object]]::new()
function Run([string]$Name,[string]$Exe,[string[]]$Arguments) {
    $si = [Diagnostics.ProcessStartInfo]::new()
    $si.FileName = (Get-Command $Exe -CommandType Application | Select-Object -First 1).Source
    $si.WorkingDirectory = $repo
    $si.UseShellExecute = $false
    $si.CreateNoWindow = $true
    if ($si.PSObject.Properties['ArgumentList'] -and $null -ne $si.ArgumentList) {
        foreach ($item in $Arguments) {$si.ArgumentList.Add($item)}
    } else {
        $si.Arguments = ($Arguments | ForEach-Object {
            if ($_ -match '[\s"]') { '"' + ($_ -replace '"', '\"') + '"' } else { $_ }
        }) -join ' '
    }
    $watch = [Diagnostics.Stopwatch]::StartNew()
    $p = [Diagnostics.Process]::Start($si)
    $peak = 0L
    do {
        try {$p.Refresh(); $peak = [Math]::Max($peak, $p.PeakWorkingSet64)} catch [InvalidOperationException] {}
    } until ($p.WaitForExit(50))
    $watch.Stop()
    if ($p.ExitCode -ne 0) {throw "$Name (exit $($p.ExitCode))"}
    $metrics.Add([ordered]@{step=$Name;seconds=$watch.Elapsed.TotalSeconds;peakWorkingSetBytes=$peak})
    $p.Dispose()
}
Push-Location $repo
try {
    $sourceHash=(Get-FileHash 'review/seams.rs').Hash
    $parts=Join-Path $WorkDir "part-$sourceHash"
    $full=Join-Path $WorkDir "full-$sourceHash"
    $ex=Join-Path $WorkDir 'seams.exe'
    $target=Join-Path $WorkDir 'target'
    Run 'rustc' 'rustc' @('--edition=2021','-O','review/seams.rs','-o',$ex)
    Run 'all mask classes k=2..10' $ex @($parts)
    Run 'all labelled masks k=2..7' $ex @($full,'full-small')
    Run 'census, stages, directions' 'node' @('review/coverage.cjs',$parts,$full,$WorkDir)
    $jobsFile=Join-Path $WorkDir 'low-jobs.json'
    $lowFile=Join-Path $WorkDir 'low.json'
    Run 'small residual inputs' 'node' @('review/low-jobs.cjs',$parts,$jobsFile)
    Run 'compile small certificate producer' 'cargo' @('build','--release','--locked','--offline','--manifest-path','review/Cargo.toml','--target-dir',$target)
    Run 'small residual proofs' (Join-Path $target 'release/low-certificates.exe') @($jobsFile,$lowFile)
    $replay=Join-Path $WorkDir 'replay-partitions.json'
    Run 'historical predicates on every residual key' (Join-Path $target 'release/low-certificates.exe') @('compare-partitions',$parts,$replay)
    Run 'compare post-circuit key sets' 'node' @('review/compare.cjs',$WorkDir)
    Run 'mixed lengths and mutations' 'node' @('review/transport.cjs',$WorkDir)
    Run 'length-domain coverage' 'node' @('review/domains.cjs',$parts,$full,$WorkDir)
    foreach ($name in @('coverage','detours','low','domains','transport')) {
        $saved=Join-Path $PSScriptRoot "$name.json"
        if ((Test-Path $saved) -and (Get-FileHash $saved).Hash -ne (Get-FileHash (Join-Path $WorkDir "$name.json")).Hash) {throw "Digest mismatch $name"}
    }
    if ($Historical) {
        foreach ($f in (Get-ChildItem 'verify-*.cjs' | Sort-Object Name)) {Run $f.Name 'node' @($f.FullName)}
        Run 'rust test suite' 'cargo' @('test','--locked','--offline','--manifest-path','rust/Cargo.toml','--target-dir',$target)
        $archive=Join-Path $WorkDir 'ten-replay.json'
        Run 'historical generation' 'cargo' @('run','--release','--locked','--offline','--config','profile.release.lto=false','--config','profile.release.codegen-units=16','--manifest-path','rust/Cargo.toml','--target-dir',$target,'--','ten-switch-census',$archive)
        Run 'historical replay validation' 'node' @('verify-ten-switch.cjs',$archive)
    }
    if ($Lean) {
        $psExe = if (Get-Command pwsh -ErrorAction SilentlyContinue) { 'pwsh' } else { 'powershell' }
        Run 'C4 Lean modules' $psExe @('-NoProfile','-ExecutionPolicy','Bypass','-File','verify-c4.ps1')
    }
} finally {
    $metrics | ConvertTo-Json -Depth 4 | Set-Content -Encoding utf8 (Join-Path $WorkDir 'resources.json')
    Pop-Location
}

