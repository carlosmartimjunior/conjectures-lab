# Formalização em Lean 4 da Conjectura 7.8 de Kazazi — Status (Fases 1 e 2 Concluídas)

Formalização completa em **Lean `v4.35.0` + Mathlib** (usando a Mathlib pré-compilada em `../../solved-conjectures/lean/.lake/packages` via `LEAN_PATH`), integralmente isolada em `kazazi-backbite-reconfig/lean/`.

**Política estrita (100% atendida em todos os 7 módulos):**
- Zero `sorry` / `admit`
- Zero `axiom` customizado
- Zero `native_decide` (`Lean.ofReduceBool`)
- Zero erros e zero warnings do compilador Lean 4.35.0
- Todos os **38 teoremas auditados** por `#print axioms` dependem exclusivamente de `[propext, Classical.choice, Quot.sound]`.

---

## 1. Módulos Concluídos — Build Limpo Completo (7 / 7 PASS)

| Módulo | Linhas | Bytes | SHA-256 | Compilação limpa | Erros / Warnings | Axiomas (`#print axioms`) |
|---|---:|---:|---|---:|---:|---|
| [`KazaziDefs.lean`](KazaziDefs.lean) | 825 | 38.111 | `ec65ffbf846d323d2895b0de79fdcac25cd021deb71f436faab3dd8cfa9225a6` | 63,91 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`KazaziB1B2.lean`](KazaziB1B2.lean) | 523 | 25.040 | `45135fdde257f9a9b7f5109cb9379573e97c9f6221e5b5f72deb408e79c99d5b` | 26,14 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`Kazazi2Factor.lean`](Kazazi2Factor.lean) | 1.131 | 55.526 | `38efce738e97feb9a7cdafa36dc44fdab6d3129219ca658ba623a996dfee463b` | 19,56 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`KazaziWindow.lean`](KazaziWindow.lean) | 976 | 49.210 | `8e9fccdb01d9adab613d6fc8161bfd53d9960518a030c0e90b28120806c48855` | 26,55 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`KazaziClosure.lean`](KazaziClosure.lean) | 1.287 | 65.160 | `dc8f6e0269e837d7d0e5601dcdc3c897aa79a60c748b69d34c641fbf9f1c5e6f` | 36,43 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`KazaziReconnect.lean`](KazaziReconnect.lean) | 812 | 43.565 | `ef56b5663115c919760d579fc95c8788e2b9ae5eafa385f8d534c6eb988c85fa` | 18,53 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`KazaziGlobal.lean`](KazaziGlobal.lean) | 105 | 5.218 | `5659b7549816ce3151e25e37ad02b32dbf9f3da995da594051d66d62dbcdabd3` | 14,91 s | 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| [`verify-lean.ps1`](verify-lean.ps1) | — | 1.504 | `c0f955c2b158756ca4a8dcf50db1daf41363af1b616eaf1901a90a64f8f5adca` | — | — | Compatível com PowerShell 5.1 e 7 |

**Total:** 5.659 linhas de Lean 4, build limpo completo em **206,03 s**, 0 erros, 0 warnings.

---

## 2. Inventário de Definições e Teoremas Verificados

### Fase 1 — Definições, B1–B2 e Redução a Ciclos (§1 de `review/MANUSCRITO.md`)
- **`KazaziDefs.lean`:** `IsHamPath`, `SameHamPath`, `UndirHamPath`, `backbiteAt`, `LeftBackbiteStep` (incluindo pivô no extremo oposto `j = p.length - 1`), `LeftBackbiteStep.symm`, `BackbiteStep`, `BackbiteRel`, `reflTransGen_backbiteRel_iff`, `IsDirac` (e equivalências `isDirac_iff_ceil_nat`, `isDirac_iff_real`, `isDirac_iff_nat_ceil_real`), `pathEdgeFinset`, `cycleEdgeFinset`, `IsHamCycle`, `IsOpening`, `IsTwoFactor`, `edgeBeta`, `edgeBeta_symm`, `edgeBeta_triangle`, `connected_of_fin`, `dirac_connected_le_three` ($n \le 3$), e a interface `LocalTheorem10` (Teorema A).
- **`KazaziB1B2.lean`:** `IsOpening.exists_rotate`, `lemma_B1`, `lemma_B2`, `connected_of_cycles_connected` e `undirHamPath_connected_of_cycles`.

### Fase 2 — Descida Global Unificada (§§2–5 de `review/MANUSCRITO.md`)
- **`Kazazi2Factor.lean`:** `hamCycleGraph`, `IsHamCycle.toTwoFactor`, `IsCyclePerm`, `permGraph`, `IsTwoFactor.exists_cyclePerm`, `numCycles`, `numCycles_pos`, `numCycles_eq_one_iff`, `revComp` / `revComp_permGraph`, `numCycles_swap_merge`, e `numCycles_le_card_sdiff_of_hamCycle`.
- **`KazaziWindow.lean` (§2):** `graphOfFinset`, `degree_edge_update`, `redGraph` / `blueGraph`, `redGraph_degree_eq_blueGraph_degree`, `RedBluePairing`, `dartStep`, simetria diedral `dartStep_rev_dartStep` e ausência de reversão de aresta não orientada `dartStep_pow_ne_revDart`, Caso A (`short_circuit_twoFactor`, $s \in \{2, 3\}$), Caso B (`WindowSubgraph`, incluindo reversão do trecho fechado de 5 arestas quando $v_1 = v_6 \land v_3 = v_8$), e o teorema unificado `exists_short_circuit_or_window`.
- **`KazaziClosure.lean` (§3):** `exists_revArc` (reversão de arco em ciclo único preservando `numCycles`), `close_long_path` (Caso 3a: fecho direto ou recolagem via Dirac em $N_G(u) \cap \sigma^{-1}(N_G(z))$), `reachable_delete_edge_of_deg_two` (via lema do aperto de mãos na componente de $h$), alongamento de $L = zu$ (Caso 3b), e o teorema unificado `exists_twoFactor_descent` ($\beta(H, T) + 3(\text{numCycles } T - 1) \le 10$ e $\beta(T, C) < \beta(H, C)$).
- **`KazaziReconnect.lean` (§4):** `isCyclePerm_swap_merge`, `reconnect_step` cobrindo todas as 6 linhas da tabela da §4 (incluindo $Y = \varnothing$ sob Dirac exato e as 5 posições de $Y \ne \varnothing$), e `reconnect_to_hamCycle` por indução em `numCycles T - 1` produzindo $J$ com $\beta(T, J) \le 3(\text{numCycles } T - 1)$ e $\beta(J, C) \le \beta(T, C)$.
- **`KazaziGlobal.lean` (§5):** `exists_hamCycle_descent` ($\beta(H, J) \le 10$ e $\beta(J, C) < \beta(H, C)$), `hamCycles_connected_fin_of_local` (indução forte em $k = \beta(H, C)$), `hamPaths_connected_of_local`, e o teorema principal:
  ```lean
  theorem kazazi_conjecture_7_8_of_local (hLocal : LocalTheorem10) :
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsDirac G →
        ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y
  ```

---

## 3. Saída Exata de `#print axioms` (Build Limpo Completo)

```text
'Kazazi.LeftBackbiteStep.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.LeftBackbiteStep.preserves_isHamPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.BackbiteStep.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.reflTransGen_backbiteRel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.isDirac_iff_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.isDirac_iff_nat_ceil_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.edgeBeta_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.edgeBeta_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.IsTwoFactor.card_edgeFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.connected_of_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.dirac_connected_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.IsOpening.exists_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma_B1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma_B2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.connected_of_cycles_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.undirHamPath_connected_of_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.IsHamCycle.toTwoFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.IsTwoFactor.exists_cyclePerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.numCycles_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.numCycles_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.revComp_permGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.numCycles_swap_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.numCycles_le_card_sdiff_of_hamCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.degree_edge_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.redGraph_degree_eq_blueGraph_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.dartStep_pow_ne_revDart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exists_short_circuit_or_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exists_revArc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.close_long_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.reachable_delete_edge_of_deg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exists_twoFactor_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.isCyclePerm_swap_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.reconnect_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.reconnect_to_hamCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exists_hamCycle_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.hamCycles_connected_fin_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.hamPaths_connected_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.kazazi_conjecture_7_8_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Reprodução

```powershell
cd kazazi-backbite-reconfig
powershell -NoProfile -ExecutionPolicy Bypass -File lean/verify-lean.ps1
```

## 5. Base local para \(\beta\le10\)

| Módulo | Resultado formal |
|---|---|
| [KazaziLocalBase](KazaziLocalBase.lean) | \(\beta=0\) implica igualdade dos ciclos como conjuntos de arestas e liga suas aberturas. \(\beta=1\) é impossível pelo equilíbrio de graus vermelho e azul. Rotas e pontes produzem argumentos indutivos estritamente menores. A indução forte reduz LocalTheorem10 a LocalCertificate, com \(2\le k\le10\). |
| [KazaziBlocks](KazaziBlocks.lean) | Existência e partição em \(k\) blocos não vazios. As junções e a aresta de fecho são exatamente as vermelhas. As azuis têm ambas as incidências em extremos de blocos. Há uma máscara de unitários e invariância de conectividade por relabelagem. |
| [KazaziTransport](KazaziTransport.lean) | Projeção de caminhos e de cada backbite por supressão, incluindo o separador ativo e o pivô oposto. Troca física entre as duas anexações. Desigualdades simultâneas de pontes em conjuntos de arestas e invariância de \(\beta\) dos ciclos subdivididos. A composição de comprimentos recebe as duas propriedades locais de preservação como hipóteses. |
| [KazaziTwoStar](KazaziTwoStar.lean) | Contagem e disjunção por incidências em cada tipo de lacuna, soma dos créditos de famílias disjuntas e existência de candidato completo no grafo real de Dirac. As duas incidências da aresta entre os centros são distintas. |
| [KazaziFilters](KazaziFilters.lean) | Custo físico e expansão por blocos de uma rotação ordinal. Descida do estágio (c) via reconexão de Dirac. O cálculo exato de custos da emenda em suporte puro recebe o conjunto de arestas do caminho. |

Os 12 módulos passaram pelo script estrito no mesmo diretório de compilação temporário. A execução começou com diretório vazio e retomou os módulos finais depois das correções. Foram conferidas 92 declarações por #print axioms, incluindo 54 nos módulos novos. Todas usam somente axiomas dentre propext, Classical.choice e Quot.sound. A busca nos fontes Lean por sorry, admit, native_decide e declarações axiom não teve ocorrências.

A interface LocalCertificate neste estágio é sobre o grafo real. Faltam a ação diedral nas coordenadas e nas testemunhas, a realização geral do transporte de aberturas e do levantamento de cada passo, a montagem das incidências de fronteira para cada máscara de ocupação, a extração da rota ordinal diretamente do par de costuras e a construção da ponte pura do estágio (c). A redução completa ao censo finito depende desses lemas. A implicação global conserva a hipótese LocalTheorem10.

Para compilar os doze módulos com falha obrigatória em avisos ou em axiomas fora da lista permitida:

~~~powershell
pwsh -NoProfile -File lean/verify-lean.ps1
~~~

## 6. Verificadores e realização dos certificados

A tabela registra a auditoria anterior. A seção 7 acompanha as pontes
acrescentadas sobre essa base.

| Frente | Resultados acrescentados | Fronteira da redução |
|---|---|---|
| Subdivisão | Todo caminho hamiltoniano tem um levantamento físico em subdividedSupport. Há lemas de abertura para a aresta subdividida no fecho e no interior. Há levantamentos explícitos para uma rotação com a nova ponta passiva e para a inserção da aresta subdividida a partir da ponta que recebe a anexação. | Falta reunir os casos locais e obter uma escolha coerente de levantamentos de backbites sucessivos. Os dois lemas de abertura produzem o ciclo pela lista aberta. A identificação de um único ciclo subdividido para todas as aberturas ainda está em aberto. |
| Ação diedral e troca | frame_order e frame_cycle_edges verificam a rotação e a reflexão de blocos em Fin k. Os lemas de slots dão a troca de extremos na reflexão e os de comprimento preservam a classificação unitária. certificate_of_frame volta ao par original e reverseTargets inverte uma ponte pela simetria do custo entre caminhos de mesma ordem. | A seleção computável de um representante por órbita do censo pertence à interface de realização. |
| Estágio 1 | sufficientPair verifica um plano nas pontas físicas, funde os nomes dos unitários e testa a cor das arestas cortadas. ordinalTurn_expands liga uma rotação aceita à rotação física para comprimentos arbitrários. Há lemas de construção de LocalCertificate a partir das rotações físicas e do fecho. | Falta certificar o encadeamento integral que lê o plano booleano e obtém todos os cortes, aberturas e cores em um BlockDecomp real. |
| Duas estrelas | TwoStarDomainCert codifica comprimentos mínimos, coordenadas livres, lacunas, modelos por incidência e linhas de ocupação. O verificador booleano testa créditos, pools, colisões e a compatibilidade das marcas. A prova de existência converte uma linha verificada em TwoStarSpec a partir de TwoStarPhysicalRow. | A interpretação da partição física e a separação entre as incidências de crescimento e as de fronteira ainda precisam ser construídas para cada BlockDecomp. A auditoria dos dados verifica as chaves dos modelos, enquanto a validade das rotas e pontes de seus payloads é uma obrigação separada. |

O estágio (c) usa stage_c_alternating_circuit, que fecha a descida sob IsDirac G por reconexão. A construção de uma ponte em suporte puro é dispensável para esta versão da redução. LocalTheorem10 ainda é uma hipótese da implicação global.

O parâmetro Clean cria um diretório de compilação novo. AuditTwoStar leu os 56 domínios históricos e o verificador Lean aceitou as 14.451 máscaras de ocupação. Esse teste usa os dados de comprimentos, os braços e as chaves dos modelos.

Os 12 módulos passaram em uma compilação a partir de diretório vazio, com Lean 4.35.0 e Mathlib, sem erros ou avisos. As auditorias por #print axioms nos módulos e no leitor executável produziram apenas subconjuntos de propext, Classical.choice e Quot.sound.

~~~powershell
pwsh -NoProfile -File lean/verify-lean.ps1 -Clean -AuditTwoStar
~~~

## 7. Pontes analíticas

### Subdivisão

`subdivideCycle` escolhe uma ordenação do ciclo subdividido que projeta para a
ordenação original. `subdivideCycle_spec` caracteriza seu conjunto de arestas.
`lift_isOpening_subdivide` usa esse mesmo ciclo tanto para aberturas que cortam
a aresta subdividida quanto para aberturas que cortam outra aresta.

`lift_backbiteStep_subdivide` e `lift_backbiteReach_subdivide` ligam
representantes físicos arbitrários dos extremos de uma rotação ou rota.
O levantamento ativa a ponta antiga quando a nova aresta une dois vértices
antigos e ativa o vértice novo quando a rotação insere a aresta subdividida.
Quando dois representantes da mesma projeção usam anexações opostas,
`subdivided_path_fiber` fornece a rotação de troca. A remoção da aresta
subdividida já está coberta pelo caso em que a aresta inserida une dois
vértices antigos.

`lift_opening_route_subdivide` leva uma rota entre aberturas aos ciclos
subdivididos. `lift_bridge_paths_subdivide` fornece levantamentos com custo
de salto que não aumenta. `lift_localCertificate_subdivide` transporta
um certificado completo, incluindo custos terminais e saltos das pontes.
A identificação das edições físicas, incluindo a contração para lacunas
vazias, com o produto de comprimentos de `transport_route_and_bridge_across_gaps`
permanece pendente. `LocalTheorem10` continua sendo uma hipótese da implicação global.

### Estágio 1

`localCertificate_of_sufficientPair` recebe um `BlockDecomp`, os ciclos
hamiltonianos e duas costuras de `C \ H` aceitas pelo verificador booleano.
A máscara indica exatamente os blocos unitários. A prova expande a abertura
inicial, identifica as arestas físicas de cada rotação e calcula o custo
pelas costuras vermelhas removidas e pelas arestas azuis inseridas. Ela
devolve `LocalCertificate G H C k` para os comprimentos da decomposição.

### Realização Two-Star

A partição física retém os prefixos e sufixos de âncoras e ordena as lacunas
livres conforme `freeBlocks`. `twoStarDomainLayout_nodup` prova que a
concatenação das âncoras e dos interiores livres lista cada vértice uma vez.
`twoStarPhysicalOccupancy_row` escolhe a linha cujo bit coincide com a
ocupação de cada lacuna fraca.

`exists_twoStarPhysicalRow_of_blockDecomp` interpreta essa linha na
decomposição real. Para \(L\) vértices livres e \(a\) lacunas fracas ocupadas,
os conjuntos de crescimento somam \(L-a\). A prova separa as posições
de fronteira das incidências de crescimento e verifica a injetividade dos
endereços e a ausência de laços. `exists_realized_candidate_of_blockDecomp`
combina essa construção com a contagem de Dirac e retorna uma chave
anunciada com os braços realizados em \(G\).

### Verificação da rodada

O build limpo recompilou os 12 módulos com Lean 4.35.0 e Mathlib, com
0 erros e 0 avisos. A auditoria executável aceitou os 56 domínios Two-Star
e as 14.451 máscaras de ocupação. As declarações exportadas novas ou
revistas e o leitor executável passaram em `#print axioms` com apenas
subconjuntos de `propext`, `Classical.choice` e `Quot.sound`. A busca
nos fontes Lean encontrou zero ocorrências de `sorry`, `admit`,
`native_decide` ou declarações `axiom` customizadas.

~~~powershell
pwsh -NoProfile -File lean/verify-lean.ps1 -Clean -AuditTwoStar
~~~

## 8. Transporte no suporte indexado por lacunas

### Contração e composição

`contract_localCertificate` transporta as cinco variantes de
`LocalCertificate` (`routeClosure`, `reverseClosure`, `routeCost`,
`reverseCost` e `bridge`) pelo subtipo dos vértices sobreviventes,
desde que sobrem pelo menos três vértices. A projeção de rota usa
`contract_backbite_reach` e permite a reorientação dos caminhos
projetados. `contract_isOpening` identifica o ciclo projetado pelo
conjunto de arestas, inclusive quando a projeção altera a aresta de fecho.
`contract_path_edges` e `contract_cycle_edges` calculam a projeção nas
etiquetas antigas. A cardinalidade projetada prova o frescor exigido para
a contagem do primeiro conjunto de arestas. Isso funciona mesmo quando
a aresta religada já pertence ao suporte. Os dois custos terminais e
todos os saltos de uma ponte são transportados.

Em `KazaziGapFamilies.lean`, os vértices são as âncoras e marcas mais os
pares lacuna/posição em `GapVertex A q`, com `q : Fin g → Nat`.
O grafo `MarkedGaps.support` admite auxiliares entre marcas. Cada
interior livre tem grau dois por `MarkedGaps.free_degree`. As
equivalências `appendGapEquiv` e `deleteUnitGapEquiv` identificam os
tipos antes e depois das edições. A inserção ocorre junto à marca
direita. `MarkedGaps.contract_empty_adj` e `MarkedGaps.grow_adj`
verificam as equações de adjacência com as demais coordenadas arbitrárias.
`expandGapOrder_project_append` verifica a equação das ordens,
inclusive para uma lacuna lida em sentido inverso.

`MarkedGaps.hamCycle_of_tour` verifica as ordens expandidas a partir
de um teste finito nas marcas, nas lacunas e nas costuras.
`MarkedGaps.transport` usa essas ordens hamiltonianas e o certificado
da base de um separador por lacuna para produzir um certificado para
todo vetor. A composição usa `transport_route_and_bridge_across_gaps`.
O número de lacunas é independente do número de blocos.

### Suporte puro

Em `KazaziGapExamples.lean`, o registro `orbits[545]` de
`SEVEN_COVERAGE.json` tem máscara zero e palavra
`[1,-7,-2,-3,-4,-5,-6]`. `seven_residual_bridge_base` verifica a ponte
do registro com um separador por bloco. `seven_residual_bridge_all_lengths`
formaliza o resultado para os blocos de tamanhos `q i + 2`.
`seven_residual_bridge_mixed` instancia o vetor com a lacuna 0 vazia,
dois vértices livres na lacuna 1 e um nas demais.

### Chave Two-Star

O caso escolhido é `domains[0].proofs[3]` de `SEVEN_COVERAGE.json`,
padrão `[[2,8]]`, para a palavra `[1,-5,-6,-7,4,3,2]` e piso 2 nos
sete blocos. O braço une o centro esquerdo na âncora 8 à âncora 2.
`seven_twoStar_anchor_key_all_lengths` transporta esse modelo para
todo vetor dos sete comprimentos livres. A versão
`seven_twoStar_anchor_key_in_ambient_all_lengths` recebe uma
equivalência de rótulos que identifica as duas ordens físicas e a
adjacência do braço. A inclusão do suporte segue desses dados.
O teste finito localiza as costuras nas ordens marcadas.
`MarkedGaps.interval_of_chain` verifica as arestas internas em
todas as lacunas, inclusive uma lacuna vazia. As ordens são fechadas
antes de extrair esses trechos para incluir também a última costura.

Para fechar o domínio inteiro, resta ligar cada chave devolvida por
`exists_realized_candidate_of_blockDecomp` a um payload Lean e à
sua equivalência física de marcas. A declaração restante deve
receber a testemunha de crescimento ou de fronteira produzida para
um `BlockDecomp` que satisfaz `fitsLengths` e produzir
`LocalCertificate G H C k` para aquela chave. Para isso é
necessário construir o vetor de lacunas e a equivalência de
rótulos que identifica as ordens de `H` e `C` e as pontas dos
braços, inclusive as marcas primeira, última e consecutivas. Para
a chave fixa, as equações restantes dessa ligação são
`(expandGapOrder q (gapTourTokens sevenSourceMarks)).map e = H`,
`(expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e = C`
e a identificação do braço realizado com
`G.Adj (e (.inl 2)) (e (.inl 8))`. A realização atual enuncia a
existência de `phys` e a adjacência em `phys.slot`. A interface
com o modelo precisa conservar a identificação desses slots com
a partição de `d.blocks`. Também é necessário tratar as outras
chaves do domínio e então completar a cobertura do censo usada
por `localTheorem10_of_certificates`.

### Reprodução

A partir do diretório `kazazi-backbite-reconfig`:

~~~powershell
pwsh -NoProfile -File lean/verify-lean.ps1 -Clean -AuditTwoStar
~~~

O build limpo recompilou 14 módulos com Lean 4.35.0 e Mathlib, com
0 erros e 0 avisos. O verificador aceitou os 56 domínios Two-Star e
as 14.451 máscaras de ocupação. A auditoria das declarações novas
reportou somente subconjuntos de `propext`, `Classical.choice` e
`Quot.sound`. A busca nos fontes Lean encontrou zero ocorrências de
`sorry`, `admit`, `native_decide` ou declarações `axiom` customizadas.

## 9. Domínio Two-Star 0

O domínio tem palavra `[1,-5,-6,-7,4,3,2]`, piso 2 em cada um
dos sete blocos e centros nas âncoras 8 e 5. O arquivo
`KazaziTwoStarDomain0Data.lean` é gerado diretamente da primeira
entrada entregue pelo leitor histórico, `SEVEN_COVERAGE.json`
`domains[0]`. O script de verificação confere sua igualdade com
a saída de `lean/two-star-domain-zero.cjs`.

| Origem da chave | Chaves distintas | Ocorrências nas linhas de fronteira |
|---|---:|---:|
| Fronteira, somente âncoras | 15 | 480 |
| Fronteira, primeira ou última posição | 7 | 112 |
| Crescimento, um vértice interior | 2 | — |
| Crescimento, um par consecutivo | 5 | — |
| Total | 29 | 592 |

As 32 linhas de ocupação reutilizam o mesmo inventário de chaves.
Cada chave de âncora ocorre nas 32 linhas. Cada chave de primeira
ou última posição ocorre em 16. São 28 modelos para 29 chaves
porque as duas incidências da aresta entre os centros selecionam
o mesmo modelo. A lista anunciada pela contagem e a lista de chaves
dos payloads são iguais em Lean. A ocupação controla a
disponibilidade da chave, e a posição física é determinada pela
realização que a devolveu.

`TwoStarPayload.check` verifica os ciclos, as aberturas, os pivôs e
o custo ou fecho terminal das rotas. Nas pontes verifica os caminhos,
os dois custos terminais e todos os saltos. Os índices de pivô
gerados a partir da rota arquivada são conferidos pelo verificador
Lean. `domainZero_payload_of_key` vincula a chave aos dados
exatos do modelo e à sua prova finita.

`exists_realized_candidate_with_layout` conserva os endereços da
partição original. No ramo de fronteira a prova extrai o primeiro
ou último vértice da lacuna efetivamente endereçada. No crescimento
ela extrai o índice de `gapCandidates`. As regras de um braço
subdividem a lacuna em duas partes livres em torno da marca. As
regras sucessivas fazem isso em torno de duas marcas consecutivas,
com a aresta entre elas fixa. O prefixo e o sufixo podem ter
comprimento zero. A equivalência de rótulos decorre da igualdade
da ordem expandida com a concatenação de `d.blocks` e de essa
ordem percorrer cada vértice uma vez.

`domainZero_transport_model` aplica `MarkedGaps.transport` ao
vetor das partes livres. Os ciclos físicos fornecem as arestas de
cada bloco e as costuras. As auxiliares vêm dos braços da mesma
chave. A declaração pública `localCertificate_of_twoStarDomainZero`
usa a realização, escolhe o payload e devolve
`LocalCertificate G H C k`. `DomainZeroCompatible` exige os pisos
e a palavra azul na decomposição orientada, com rotação ou reversão
da apresentação de `C`.

As regressões cobrem `proofs[3]` com o braço 8–2, a realização
crescente que escolhe os vértices 1 e 2 numa lacuna de tamanho cinco,
um vetor misto com tamanho zero antes do par e a linha de ocupação
zero com todas as sete lacunas originais vazias.

~~~powershell
pwsh -NoProfile -File lean/verify-lean.ps1 -Clean -AuditTwoStar
~~~

O despacho do censo para `LocalTheorem10` pode aplicar
`localCertificate_of_twoStarDomainZero` assim que identificar a
palavra e o domínio de comprimentos deste caso.

O build limpo confirmou o teorema público nos 19 módulos, sem
erros nem avisos. A prova verifica cada um dos 28 payloads por
reflexividade em uma declaração própria e reúne as verificações
com `List.all_eq_true`. O inventário prova suas conjunções
separadamente e reporta apenas `propext`. Para
`localCertificate_of_twoStarDomainZero`, a auditoria reporta
`propext`, `Classical.choice` e `Quot.sound`. O verificador
executável aceitou os 56 domínios e as 14.451 máscaras.
