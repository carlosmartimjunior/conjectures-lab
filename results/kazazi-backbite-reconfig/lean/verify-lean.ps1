param(
    [string]$BuildDir = (Join-Path $env:TEMP 'kazazi-lean-v4'),
    [string]$PackagesDir = (Join-Path $PSScriptRoot '../../solved-conjectures/lean/.lake/packages'),
    [switch]$Clean,
    [switch]$AuditTwoStar,
    [string[]]$Modules = @(
        'KazaziDefs',
        'KazaziB1B2',
        'Kazazi2Factor',
        'KazaziWindow',
        'KazaziClosure',
        'KazaziReconnect',
        'KazaziGlobal',
        'KazaziLocalBase',
        'KazaziBlocks',
        'KazaziTransport',
        'KazaziGapFamilies',
        'KazaziGapExamples',
        'KazaziTwoStar',
        'KazaziTwoStarPayload',
        'KazaziMarkedRoute',
        'KazaziTwoStarDomain0Data',
        'KazaziTwoStarDomain0',
        'KazaziTwoStarDomain0Layout',
        'KazaziTwoStarDomain0Final',
        'KazaziFilters',
        'KazaziFourWords',
        'KazaziFourArchive',
        'KazaziFourBudget',
        'KazaziFourNormalization',
        'KazaziFourSeams',
        'KazaziFourSquares',
        'KazaziSquareFrame',
        'KazaziFourSwitch'
    )
)
$ErrorActionPreference = 'Stop'
$Modules = $Modules | ForEach-Object { $_ -split ',' } | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' }
$lean = Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe'
$packages = (Resolve-Path -LiteralPath $PackagesDir).Path
if ($Clean) {
    $BuildDir = Join-Path $BuildDir ([Guid]::NewGuid().ToString('N'))
}
$build = (New-Item -ItemType Directory -Force -Path $BuildDir).FullName
Write-Output "Diretorio de compilacao: $build"
$libs = Get-ChildItem -Directory -LiteralPath $packages | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$oldLeanPath = $env:LEAN_PATH
function Assert-LeanOutput([string]$Name, [object[]]$OutputLines, [int]$ExitCode) {
    $OutputLines | Write-Output
    if ($ExitCode -ne 0 -or ($OutputLines -match '\bwarning:')) {
        throw "Falhou a compilacao estrita de $Name (codigo $ExitCode)."
    }
    $outputText = $OutputLines -join "`n"
    $reports = [regex]::Matches($outputText, 'depends on axioms:\s*\[([^\]]*)\]')
    if ($reports.Count -ne [regex]::Matches($outputText, 'depends on axioms:').Count) {
        throw "Formato inesperado em #print axioms de $Name."
    }
    foreach ($report in $reports) {
        foreach ($used in ($report.Groups[1].Value -split ',\s*')) {
            if ($used.Trim() -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                throw "Axioma nao permitido em ${Name}: $used"
            }
        }
    }
}
Push-Location $PSScriptRoot
try {
    $env:LEAN_PATH = (@($build) + @($libs)) -join ';'
    foreach ($module in $Modules) {
        Write-Output "=== Verificando $module.lean ==="
        $sw = [Diagnostics.Stopwatch]::StartNew()
        $output = & $lean -j 2 -o (Join-Path $build "$module.olean") "$module.lean" 2>&1
        $code = $LASTEXITCODE
        $sw.Stop()
        Assert-LeanOutput "$module.lean" $output $code
        Write-Output ("OK: {0}.lean ({1:F2}s)" -f $module, $sw.Elapsed.TotalSeconds)
    }
    if ($AuditTwoStar) {
        foreach ($entry in @(
            @{ Script = 'four-switch-input.cjs'; File = 'KazaziFourArchive.lean' },
            @{ Script = 'four-square-models.cjs'; File = 'KazaziFourSquares.lean' }
        )) {
            $sourceLines = & node $entry.Script
            if ($LASTEXITCODE -ne 0) { throw "Falhou a geração de $($entry.File)." }
            $recorded = Get-Content -LiteralPath $entry.File
            if (($sourceLines -join "`n") -cne ($recorded -join "`n").TrimEnd()) {
                throw "$($entry.File) difere dos certificados arquivados."
            }
        }
        $domainZeroSource = & node two-star-domain-zero.cjs
        if ($LASTEXITCODE -ne 0) { throw 'Falhou a geracao do dominio Two-Star 0.' }
        $domainZeroFile = Get-Content -LiteralPath KazaziTwoStarDomain0Data.lean
        if (($domainZeroSource -join "`n") -cne ($domainZeroFile -join "`n").TrimEnd()) {
            throw 'KazaziTwoStarDomain0Data.lean difere do dominio 0 do artefato.'
        }
        $inputRows = & node two-star-input.cjs
        if ($LASTEXITCODE -ne 0) { throw 'Falhou a leitura dos certificados Two-Star.' }
        $auditOutput = $inputRows | & $lean --run CheckTwoStarDomains.lean 2>&1
        Assert-LeanOutput 'CheckTwoStarDomains.lean' $auditOutput $LASTEXITCODE
    }
} finally {
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
