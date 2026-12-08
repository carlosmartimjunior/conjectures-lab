# Auditoria Local, Mapa de Dependências e Manifesto de Reprodutibilidade ($\beta \le 10$)

Este relatório acompanha o manuscrito autônomo [`MANUSCRITO.md`](MANUSCRITO.md) e o teorema de transporte [`TRANSPORTE.md`](TRANSPORTE.md), fornecendo a auditoria independente da base computacional **Teorema A** ($\beta(H, C) \le 10$ sob $\delta(G) \ge \lceil n/2 \rceil$) e da cadeia completa de dependências que sustenta a demonstração da Conjectura 7.8 de Kazazi (`arXiv:2610.05068v1`).

Todos os certificados históricos na raiz do repositório foram preservados intactos; todos os artefatos da nova auditoria independente residem em `review/`.

---

## 1. Mapa Mínimo de Dependências e Aciclicidade das Induções

### 1.1 Cadeia Crítica da Prova Final (Versão Auditada em `review/`)

A prova final separa estritamente a **base local ($\beta \le 10$)** da **descida global ($\beta > 10$)**, eliminando qualquer circularidade:

| Nó | Hipótese | Conclusão realmente usada | Onde demonstrado / certificado | Direção da indução | Tipo |
|---|---|---|---|---|---|
| **Definições & Kazazi 7.8** | Grafo simples finito $G$, ordem $n \ge 1$, $\delta(G) \ge \lceil n/2 \rceil$ | Estados = caminhos hamiltonianos até reversão; backbite com pivô $p_j$ ($3 \le j \le n$, incluindo $p_n$); inverso usa o mesmo pivô | [`MANUSCRITO.md`](MANUSCRITO.md) §1; Kazazi (`arXiv:2610.05068v1`, §§1 e 7) | Base | Escrita |
| **Ordens triviais ($n \le 3$)** | $n \in \{0, 1, 2, 3\}$ e $\delta \ge \lceil n/2 \rceil$ | $n=1$ (vacuamente verdadeiro, 1 caminho), $n=2$ ($K_2$, 1 caminho), $n=3$ ($K_3$, B1 aplica-se) | [`MANUSCRITO.md`](MANUSCRITO.md) §5 | Base | Escrita |
| **Lemas B1 e B2** | $n \ge 3$, $\delta(G) \ge \lceil n/2 \rceil$ | B1: todas as aberturas de um ciclo se ligam em $R(G)$; B2: todo caminho $A$ chega em $\le 1$ backbite a uma abertura de ciclo $K$ com $|K\setminus A|\le 2, |A\setminus K|\le 1$ | [`MANUSCRITO.md`](MANUSCRITO.md) §1; [`PHASE2_BLUEPRINT.md`](../PHASE2_BLUEPRINT.md) | Independente de $k$ | Escrita |
| **Lema de Transporte** | Suporte $S = H \cup C \cup L$ com separadores de grau 2 em $S$ | Contração e subdivisão preservam existência de rotas, custos $b_H, b_C$ e saltos $|A\setminus B|$ de pontes, e transportam modelos + desigualdade Two-Star para todos os comprimentos independentes $(p_0,\dots,p_{k-1})$ | [`TRANSPORTE.md`](TRANSPORTE.md); regressões em [`transport.cjs`](transport.cjs) e [`domains.cjs`](domains.cjs) | Indução finita no nº de edições por lacuna | Escrita + testes em 14.368 modelos |
| **Lema dos Filtros em Massa** | $2 \le k \le 10$, $\beta(H, C) = k$, $s \ge 0$ | (i) Par de arestas azuis de `sufficient()` implica 2 passos monotônicos ($b_T \le k-3$) ou fecho em 1 passo ($\beta \le k-2$); (ii) circuito simples alternante $2r$ ($2 \le r \le k-4$, $\le 2$ comp. em $H\triangle\Gamma$ ou $C\triangle\Gamma$) implica ponte $m=1, d=0$ ($b_H, b_C \le k-3$) | [`TEN_SWITCH_AND_KPS_COROLLARY.md`](../TEN_SWITCH_AND_KPS_COROLLARY.md) §1.1; [`seams.rs`](seams.rs); [`coverage.cjs`](coverage.cjs) | Reduz $k$ a $\beta' < k$ | Escrita + checagem exata por objeto |
| **Base Local $\beta \in \{0, 1\}$** | $H, C$ ciclos hamiltonianos | $k=0$: B1 liga todas as aberturas; $k=1$: impossível em grafos simples | [`MANUSCRITO.md`](MANUSCRITO.md) §6 | Base da indução local | Escrita |
| **Base Local $k \in \{2, 3\}$** | $\beta(H, C) \in \{2, 3\}$, $\forall s \ge 0, p_i \ge 1$ | Todos os 8 pares físicos ($1$ em $k=2$; $7$ em $k=3$) têm rota direta em suporte $P_{1/3}$ com transporte a todos os $p_i$ | [`seams.rs`](seams.rs) (`full-small`) + [`domains.cjs`](domains.cjs) (`tiny`) | Reduz a $\beta' < k$ | Computacional + Transporte |
| **Base Local $k \in \{4, 5, 6\}$** | $\beta(H, C) \in \{4, 5, 6\}$, $\forall s \ge 0, p_i \ge 1$ | **15.451** pares físicos (`67 + 924 + 14.460`): filtros + **24 órbitas residuais** certificadas em **29 domínios** (`13` pure-$P$ + `16` Two-Star) sem dependência dos desdobramentos históricos de blocos curtos | [`seams.rs`](seams.rs) + [`low-jobs.cjs`](low-jobs.cjs) + [`low.rs`](low.rs) + [`domains.cjs`](domains.cjs) (e historicamente `FOUR_SWITCH`, `FIVE_SWITCH`, `SIX_SWITCH`) | Reduz a $\beta' < k$ | Computacional independente + Transporte |
| **Base Local $k \in \{7, 8, 9, 10\}$** | $\beta(H, C) \in \{7..10\}$, $\forall s \ge 0, p_i \ge 1$ | **4.051.945.360** pares físicos (`270.200 + 5.820.376 + 142.413.952 + 3.903.440.832`): filtros + `1.895` desvios persistentes individuais + pontes $m \le 2$ + **32 órbitas residuais** em **40 domínios Two-Star** cobrindo 100% de $\mathbb{Z}_{\ge 1}^k$ | [`seams.rs`](seams.rs) + [`coverage.cjs`](coverage.cjs) + [`compare.cjs`](compare.cjs) + [`transport.cjs`](transport.cjs) + [`domains.cjs`](domains.cjs) + históricos `SEVEN`, `EIGHT`, `NINE`, `TEN` | Reduz a $\beta' < k \le 10$ | Computacional independente + Transporte |
| **Descida Global ($\beta > 10$)** | Teorema A ($\beta \le 10$), $n \ge 3$, $\delta \ge \lceil n/2 \rceil$, $k = \beta(H, C) > 10$ | Extração de circuito curto ($s \in \{2,3\}$) ou janela admissível (permitindo vértices repetidos) $\to$ fecho de $D$ (com alongamento pelo alvo se $L = zu$) $\to$ reconexão unificada sob Dirac único (incluindo $Y = \varnothing \implies n$ par e arestas cruzadas $aw, bv$) $\to$ ciclo $J$ com $\beta(H, J) \le r + 3(t-1) \le 10$ e $\beta(J, C) < k$ | [`MANUSCRITO.md`](MANUSCRITO.md) §§2–5 (unificando [`KPS_ODD_RECONNECTION_LEMMA.md`](../KPS_ODD_RECONNECTION_LEMMA.md), [`KPS_ODD_LAYER_THEOREM.md`](../KPS_ODD_LAYER_THEOREM.md), [`KPS_EVEN_EXACT_LAYER_THEOREM.md`](../KPS_EVEN_EXACT_LAYER_THEOREM.md); adaptação de Kleer–Patel–Stroh, *EJC* 27(4) 2020, Lema 3, pp. 7–9) | Indução forte em $k > 10$ usando Teorema A no salto $H \to J$ e HI em $J \to C$ | **100% escrita** (certificados KPS históricos são apenas controles de regressão) |

**Verificação da direção das induções:**
- **Teorema A ($\beta \le 10$)** é provado por indução finita $k = 0 \to 2 \to 3 \to \cdots \to 10$: toda chegada de rota usa $b_T \le k - 3$ (que por B2 fecha em ciclo com $\beta \le k - 1$) ou fecho explícito no suporte com $\beta \le k - 1$; toda ponte $A_1, \dots, A_m$ usa $b_H(A_1), b_C(A_m) \le k - 3$ e $|E(A_r) \setminus E(A_{r+1})| \le k - 4$, garantindo $\beta(H, K_{A_1}), \beta(K_{A_r}, K_{A_{r+1}}), \beta(K_{A_m}, C) \le k - 1$ estritamente menor que $k$. **Nenhuma etapa de $\beta \le 10$ invoca a descida global ($\beta > 10$).**
- **Descida global ($\beta > 10$)** assume Teorema A apenas como caixa preta para o salto $\beta(H, J) \le 10$, e aplica a hipótese de indução forte em $\beta(J, C) \le k - g < k$, utilizando **a mesma abertura prescrita de $J$** nos dois trechos.

### 1.2 Relação com a Cadeia Histórica e Inventário Lean 4

- **Documentos históricos auditados:** [`C4_PAIR_THEOREM.md`](../C4_PAIR_THEOREM.md), [`FIVE_SWITCH_BACKBITE_THEOREM.md`](../FIVE_SWITCH_BACKBITE_THEOREM.md), [`SIX_SWITCH_BACKBITE_THEOREM.md`](../SIX_SWITCH_BACKBITE_THEOREM.md), [`SEVEN_SWITCH_BACKBITE_THEOREM.md`](../SEVEN_SWITCH_BACKBITE_THEOREM.md), [`EIGHT_BRIDGE_PROBE_AUDIT.md`](../EIGHT_BRIDGE_PROBE_AUDIT.md), [`NINE_BRIDGE_AND_SURVIVOR_CLASSIFICATION.md`](../NINE_BRIDGE_AND_SURVIVOR_CLASSIFICATION.md), [`TEN_SWITCH_AND_KPS_COROLLARY.md`](../TEN_SWITCH_AND_KPS_COROLLARY.md), [`KPS_ODD_RECONNECTION_LEMMA.md`](../KPS_ODD_RECONNECTION_LEMMA.md), [`KPS_ODD_LAYER_THEOREM.md`](../KPS_ODD_LAYER_THEOREM.md), [`KPS_EVEN_EXACT_LAYER_THEOREM.md`](../KPS_EVEN_EXACT_LAYER_THEOREM.md) e [`KPS_EVEN_EXACT_WINDOW_AUDIT.md`](../KPS_EVEN_EXACT_WINDOW_AUDIT.md).
- **Status da formalização em Lean 4 (`v4.35.0`):** existem **13 módulos Lean** na raiz do repositório (`DiracCompensation.lean`, `C4Graph.lean`, `C4Model.lean`, `C4Degree.lean`, `C4Seams.lean`, `C4Traversal.lean`, `C4Obstruction.lean`, `C4Ends.lean`, `C4Counting.lean`, `C4Cycles.lean`, `C4Lower.lean`, `C4Distance.lean`, `C4GrowingPairs.lean`), compilados por [`verify-c4.ps1`](../verify-c4.ps1). Eles formalizam **apenas** a contagem de pares sobreviventes de uma família anterior de $C_4$ com um bloco crescente (`Kazazi.survivingCuts`, `Kazazi.C4.live_bound`, `Kazazi.C4.no_balanced_one`, `Kazazi.C4.Growing.*`), usando somente os axiomas padrão `[propext, Classical.choice, Quot.sound]`. **Nem o Teorema A ($\beta \le 10$), nem o Lema de Transporte, nem a Descida Global estão formalizados em Lean**; todos esses dependem de prova escrita (em `MANUSCRITO.md` e `TRANSPORTE.md`) e dos certificados computacionais auditados abaixo.

---

## 2. Censo Independente por Costuras Físicas (`review/seams.rs`)

### 2.1 Por que a Representação é Estruturalmente Independente

Os geradores históricos (`four_switch.rs`, `five_switch.rs`, `six_shared.rs`, `seven_coverage.rs`, `nine_bridge_census.rs`, `ten_switch_census.rs`) enumeram **palavras cíclicas assinadas** de blocos, deduzem deduplicação de sinais de unitários por regras de âncora e classificam estágios por predicados ordinais sobre palavras.

O segundo gerador [`review/seams.rs`](seams.rs) (311 linhas em Rust puro `std`, zero código compartilhado com `rust/src/`) opera por uma representação completamente distinta:
1. **Slots físicos de grau e floresta geradora (`mate[]`):** fixados $k$ e uma máscara $m \in \{0, \dots, 2^k - 1\}$ de blocos unitários, constrói o grafo físico de $n = 2k - s$ vértices com o ciclo $H = (0, 1, \dots, n-1, 0)$, suas $k$ arestas vermelhas `red` e $n - k$ arestas comuns `common`. Cada bloco não unitário expõe 2 pontas distintas (1 slot livre cada); cada bloco unitário expõe 1 vértice com 2 slots livres consecutivos (`v[2i] = v[2i+1]`). O emparelhamento dos $2k$ slots em $k$ arestas azuis proibindo `red`, `common`, laços e arestas duplicadas mantém a permutação `mate[]` das pontas dos caminhos correntes, aceitando o fechamento de ciclo **se e somente se** o último par de slots fecha o único caminho remanescente (`(mate[a] == t) == (rem == 1 << t)`).
2. **Deduplicação física exata de unitários:** em um unitário de slots `2q, 2q+1`, a regra `t % 2 == 1 && vertices[t-1] == j && free >> (t-1) & 1 != 0` força o uso do primeiro slot antes do segundo, e `b[i] != 0 && j < b[i].trailing_zeros()` ordena seus dois vizinhos azuis — gerando cada conjunto não ordenado de $k$ arestas azuis **exatamente uma vez**, sem sinais redundantes.
3. **Universo exato por inclusão–exclusão (`universe(k, n, m)`):** calcula independentemente o número exato de ciclos hamiltonianos simples que contêm todas as $n - k$ arestas comuns e **nenhuma** das $k$ arestas vermelhas:
   $$U(k, m) = \sum_{S \subseteq R} (-1)^{|S|} \cdot f(k - |S|, \text{sing}(m, S)), \qquad f(b, \sigma) = \begin{cases} 1 & b = 0, \\ \frac{(b-1)! \, 2^{b - \sigma}}{2} & b \ge 1, \end{cases}$$
   onde $\text{sing}(m, S)$ conta blocos unitários sem incidência em $S$.
4. **Poda monotônica pré-computada (`sufficient(n, &red)`):** antes da busca, enumera todos os pares de arestas não-$H$ `{e, f}` que fornecem 2 backbites monotônicos consecutivos em $H \to C$ (e, para $m \ne 0$, também os pares de fecho `E` em 1 passo). Como a existência de `{e, f} \subseteq C \setminus H` é monotônica no conjunto parcial de arestas azuis e independe do resto de $C$, qualquer ramo que tenta inserir ambos é podado sem perder nenhum sobrevivente de Estágio 1. Para $k \in \{2..7\}$, o modo `full-small` desativa **toda poda** (`bans.fill([0; 3])`) e regenera 100% dos ciclos físicos em todas as $2^k$ máscaras rotuladas.

### 2.2 Prova das Duas Direções da Cobertura

- **Direção 1 (todo par físico $(H, C)$ com $\beta(H, C) = k$ aparece):** removendo as $k$ arestas de $H \setminus C$ de $H$, restam $k$ caminhos comuns (unitários quando há cortes consecutivos, inclusive $s = k$ quando todos são unitários). Como cada interior de bloco não unitário já usa suas duas incidências em $H \cap C$, $C \setminus H$ é necessariamente um emparelhamento de $k$ arestas simples disjunto de $E(H)$ conectando os $2k$ slots em um único ciclo hamiltoniano. A simetria diedral $D_k$ sobre $H$ particiona as $2^k$ máscaras em classes canônicas (`ms = images(k, mask)`), preservando isomorfismo físico de $(H, C)$ e transportando comprimentos $(p_0, \dots, p_{k-1})$ pela mesma permutação diedral. No modo sem poda `full-small` ($k = 2..7$, `252` máscaras rotuladas), `seams.rs` confirma `assert_eq!(keys.len(), universe(k, n, m))` em **252/252** máscaras, e [`coverage.cjs`](coverage.cjs) (`exactSmall`) comprova **bijeção 1-a-1 exata** (0 faltantes, 0 extras) entre os conjuntos de chaves físicas e os arquivos históricos de $k = 4, 5, 7$ e $k = 6, m = 0$.
- **Direção 2 (todo objeto aceito reconstrói dois ciclos físicos com $\beta = k$):** em cada folha de `seams.rs`, o percurso `walk[..n]` valida hamiltonicidade simples (`assert_eq!(seen >> j & 1, 0)` e `assert_eq!(j, 0)`); em [`coverage.cjs`](coverage.cjs), cada chave física exportada é decodificada de volta para arestas e tem $|E(H) \setminus E(C)| = k$ recalculado diretamente (`outside(p.concat(p[0]), edges(h, true)) === k`). As órbitas sob $D_k \times \{H \leftrightarrow C\}$ (`orbit(p)`) são construídas **caminhando fisicamente sobre $H$ e sobre $C$** nos dois sentidos e cortando após cada aresta não comum, o que calcula diretamente a nova máscara e o peso do estabilizador (`assert.equal(images.length, e.n)`). A troca $H \leftrightarrow C$ apenas inverte o sentido `H->C` $\leftrightarrow$ `C->H` das rotas e permuta as coordenadas de comprimento pelos blocos comuns.

### 2.3 Tabela Completa por $k \in \{2..10\}$ e Comparação Além de Contagens

Foram efetivamente regeneradas **todas as 206 classes canônicas de máscara $D_k$** para $k = 2..10$ (`part-<hash>`) e **todas as 252 máscaras rotuladas sem poda** para $k = 2..7$ (`full-<hash>`):

| $k$ | Classes $D_k$ | Pares $s = 0$ | Pares $s \ge 1$ | Total Pares Físicos | Resolvidos Estágio 1 | Estágio (c) ($C_4$ / $2r$) | Estágio (d) (desvios $P$) | Resíduo Duro (pares) | Órbitas Residuais Certificadas (Domínios) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **2** | 3 | 1 | 0 | **1** | 1 | 0 | 0 | 0 | 1 par em `tiny` (pure-$P$) |
| **3** | 4 | 4 | 3 | **7** | 6 | 0 | 0 | 1 | 7 pares em `tiny` (pure-$P$) |
| **4** | 6 | 25 | 42 | **67** | 66 | 0 | 0 | 1 | 1 órbita em `low.json` (`2` dom.: `1` pure, `1` Two-Star) |
| **5** | 8 | 208 | 716 | **924** | 881 | 0 | 0 | 43 | 8 órbitas em `low.json` (`9` dom.: `6` pure, `3` Two-Star) |
| **6** | 13 | 2.121 | 12.339 | **14.460** | 14.358 | 0 | 0 | 102 | 15 órbitas em `low.json` (`18` dom.: `6` pure, `12` Two-Star) |
| **7** | 18 | 25.828 | 244.372 | **270.200** | 269.712 | 0 | 28 | 460 | `10.324` pure-$P$ + **2** Two-Star (`4` dom.) |
| **8** | 30 | 365.457 | 5.454.919 | **5.820.376** | 5.816.187 | 0 | 3.643 | 546 | `28`+`11` pontes $P$ + **2** Two-Star (`4` dom.) |
| **9** | 46 | 5.895.104 | 136.518.848 | **142.413.952** | 142.379.657 | 10.809 / 10.691 | 12.446 | 349 | `15`+`1` pontes $P$ + **10** Two-Star (`12` dom.) |
| **10** | 78 | 106.794.993 | 3.796.645.839 | **3.903.440.832** | 3.903.132.339 | 121.165 / 138.622 | 47.160 | 1.546 | `49`+`11` pontes $P$ + **18** Two-Star (`20` dom.) |
| **Total** | **206** | **113.083.741** | **3.938.877.078** | **4.051.960.819** | **4.051.599.207** | **281.287** | **63.277** | **3.048** | **100% coberto sem lacunas nem sobreposições** |

**Equivalência de conjuntos (não apenas contagens):**
1. **Conjuntos exatos de IDs físicos ($k = 2..7$):** `exactSmall` em [`coverage.cjs`](coverage.cjs) comparou elemento a elemento todas as `252` partições sem poda contra os arquivos históricos de $k = 4, 5, 7$ e $k = 6, m = 0$ — **0 faltantes, 0 extras**.
2. **Conjuntos exatos de órbitas duras e pesos de estabilizador ($k = 6..10$):** o campo `domain` de [`coverage.json`](coverage.json) confirma igualdade exata de conjuntos e pesos em todas as 8 famílias comparadas:
   - `6/s>=1`: `2/2` | `7/s>=1`: `3/3` | `8/s=0`: `30/30` | `8/s>=1`: `11/11` | `9/s=0`: `23/23` | `9/s>=1`: `3/3` | `10/s=0`: `65/65` | `10/s>=1`: `13/13` — **0 faltantes, 0 extras, 0 pesos divergentes**.
3. **Digests SHA-256 de fluxos canônicos pós-circuito em todas as 206 partições:** `low-certificates compare-partitions` reaplicou os predicados históricos (`physical_stage1_check_fast` e `find_stage_c_shared`) sobre **cada chave residual** exportada por `seams.rs`, e [`compare.cjs`](compare.cjs) confirmou **206/206 digests SHA-256 idênticos** (p.ex., em `10/0`, `postC = 125aa975ec2fb506b22e215d45c25880e6db2903b7dc21ce8a6b9edd69b80f22`, `d = 44.590` e `hard = 1.306`; em `9/0`, `postC = eeec5c98ce126d45fe450ef3e349e28c6a754591b5c99d5e69152ebc19852edc`, `d = 11.645` e `hard = 313`).

---

## 3. Verificação da Descida por Estágio, Resolução do Estágio (d) de $k = 10$ e Auditoria Two-Star

1. **Estágio 1 (2 passos monotônicos e fecho `E`):** validado por lema analítico (cada par `{e, f}` em `sufficient()` opera exclusivamente em costuras, mantendo intactos todos os blocos não unitários e reduzindo $b_T$ a $\le k - 3$ ou fechando em $\beta \le k - 2$) + confirmação cruzada chave a chave por `compare-partitions` (`assert!(!physical_stage1_check_fast(...))` em todas as chaves sobreviventes de `seams.rs`).
2. **Estágio (c) (circuito simples alternante $2r$, $2 \le r \le k - 4$, $\le 2$ componentes):** validado pelo Lema 1.1 de [`TEN_SWITCH_AND_KPS_COROLLARY.md`](../TEN_SWITCH_AND_KPS_COROLLARY.md) (válido para $s \ge 0$ arbitrário, inclusive vértices unitários de grau 4 em $H \triangle C$), com verificação independente das hipóteses em cada objeto atribuído ao estágio em [`coverage.cjs`](coverage.cjs) (`gamma()` verifica alternância de cores, simplicidade, regularidade 2 de $B \triangle \Gamma$ e $\le 2$ componentes) e conferência de 23+13 testemunhas explícitas em `verify-ten-switch.cjs`.
3. **Resolução expressa da divergência no Estágio (d) de $k = 10$:**
   - **Problema identificado:** em [`rust/src/ten_switch_census.rs`](../rust/src/ten_switch_census.rs) (linhas 3326–3330 e 1545–1549), o código histórico combinava `(Some((d1, p1)), Some((d2, p2))) => Some((d1.min(d2), p1 || p2))`, o que logicamente podia atribuir a uma mesma órbita a profundidade vinda de um sentido e a persistência vinda do sentido oposto.
   - **Verificação corretiva em `review/`:** [`coverage.cjs`](coverage.cjs) (`detour(H, C, k, mask, limit=3)`, linhas 79–96) procura **uma única rota individual** (em `H->C` ou em `C->H`) que satisfaz simultaneamente profundidade $\le 3$ **e** aresta interna persistente em todos os blocos não unitários; exporta todas as **1.895 testemunhas individuais** em [`detours.json`](detours.json) (`7/s>=1: 2`, `8/s=0: 134`, `8/s>=1: 27`, `9/s=0: 409`, `9/s>=1: 27`, `10/s=0: 1.218`, `10/s>=1: 78`); e [`transport.cjs`](transport.cjs) revalida cada rota individual, sua persistência e seu transporte em comprimentos mistos, confirmando **`depth10: {"3": 1218}`** — **1.218/1.218** órbitas de Estágio (d) de $k = 10$ ($s = 0$) possuem de fato uma testemunha individual de profundidade exatamente 3 que é persistente no mesmo sentido.
   - **Impacto no Teorema A:** **nenhum.** Mesmo que alguma órbita tivesse profundidade $> 3$ ou não fosse persistente, a existência necessária ao Teorema A depende apenas de existir uma rota positiva na base $1/3$ (que o teorema de transporte em [`TRANSPORTE.md`](TRANSPORTE.md) levanta e contrai via separadores de grau 2 independentemente de persistência).
4. **Busca limitada vs. BFS esgotada:** para rotas positivas, `detour(..., limit=3)` é uma busca limitada cuja saída é validada individualmente passo a passo; para classificar as **148** órbitas duras como sem chegada unilateral em $P_{1/3}$, `noArrival` em [`coverage.cjs`](coverage.cjs) executa **BFS completamente esgotada** (sem limite de profundidade nem de estados) nos dois sentidos e registra as cardinalidades exatas alcançadas em [`coverage.json`](coverage.json).
5. **Auditoria Two-Star completa (100% dos domínios $k = 4..10$):**
   - [`domains.cjs`](domains.cjs) verifica: (i) partição exata sem lacunas nem sobreposições de todos os domínios de comprimento (`partition()`), tanto nos **24 grupos de `low.json`** ($k = 4, 5, 6$: `29` domínios = `13` pure-$P$ + `16` Two-Star) quanto nos **32 grupos grandes** ($k = 7, 8, 9, 10$: **40 domínios Two-Star**), e (ii) execução integral de `checkStar()` sobre **todos os 16 domínios Two-Star de `low.json`** e **todos os 40 domínios Two-Star grandes** (`largeStarAudit`: **40 certificados**, **1.642 modelos**, **14.215 máscaras de ocupação**, **folga mínima `+1`**).
   - Em cada máscara de ocupação, `checkStar()` verifica: ausência de laços, pertença aos pools ativos `leftPool/rightPool`, inexistência de colisões de incidência no mesmo centro, proibição de pares incompatíveis na mesma lacuna (`x >= 40 && y >= 40 => x % 10 != y % 10`), presença de cada modelo unitário/par/crescimento no catálogo validado, e a desigualdade exata $c \ge n_0 - 1 + a$, que junto aos $L - a$ créditos de crescimento exige $\ge n - 1$ ausências contra o máximo $n - 2 - (n \bmod 2)$ permitido por Dirac (incluindo o caso em que a aresta $st$ entre os dois centros é cobrada uma vez em cada estrela).

---

## 4. Auditoria da Passagem Finito $\to$ Infinito (Resumo por Domínio)

A demonstração analítica completa (independente de extrapolação empírica) está em [`TRANSPORTE.md`](TRANSPORTE.md). A cobertura exata de todos os comprimentos independentes $(p_0, \dots, p_{k-1}) \in \mathbb{Z}_{\ge 1}^k$ resume-se assim:

| Faixa de $k$ | Vetores cobertos | Base finita / Partição de domínios | Regressão em vetores desiguais (`transport.cjs` + `domains.cjs`) |
|---|---|---|---|
| $k \in \{2, 3\}$ | $\forall s \ge 0, p_i \ge 1$ | Base $1/3$ (`8` rotas puras em `tiny`) | 8 modelos testados em comprimentos mistos |
| $k \in \{4, 5, 6\}$ | $\forall s \ge 0, p_i \ge 1$ | Filtros + `24` órbitas em `29` domínios (`low.json`: `13` pure-$P$ + `16` Two-Star; `partition()` exata) | `352` modelos de `low` (+ `8` de `tiny` = `360` modelos: `797` contrações, `1.202` subdivisões, `3` trocas de anexação) |
| $k = 7$ | $\forall s \ge 0, p_i \ge 1$ | `10.324` pure-$P$ + $S_{7,4}$ (1 dom.) + $R_7$ (3 dom.: $p_0=2$; $p_0\ge 3,p_1=2$; $p_0,p_1\ge 3$) | Incluído nos `14.008` modelos principais |
| $k = 8$ | $\forall s \ge 0, p_i \ge 1$ | $s \ge 1$ 100% pure-$P$; $s = 0$: $W_8$ (1 dom.) + $R_8$ (3 dom.) | Incluído nos `14.008` modelos principais |
| $k = 9$ | $\forall s \ge 0, p_i \ge 1$ | $s = 0$: `7` não-$R_9$ (1 dom.) + $R_9$ (3 dom.); $s \ge 1$: `S1-A`, `S1-B` (1 dom. `lo=[1,2..2]` cada) | Incluído nos `14.008` modelos principais |
| $k = 10$ | $\forall s \ge 0, p_i \ge 1$ | $s = 0$: `15` não-$R_{10}$ (1 dom.) + $R_{10}$ (3 dom.); $s \ge 1$: `S1-A`, `S1-B` (1 dom. `lo=[1,2..2]` cada) | Total principal: **`14.008` modelos** (`890` pontes, `13.118` rotas), **`34.741` contrações**, **`52.102` subdivisões**, **`16` trocas de anexação** (`0` falhas) |

---

## 5. Divergências Encontradas, Correções e Impacto no Teorema

| # | Divergência / Achado de Auditoria | Localização | Correção aplicada | Impacto no Teorema |
|---|---|---|---|---|
| **1** | **Combinação de sentidos no Estágio (d):** `min(d1, d2)` combinado com `p1 || p2` podia misturar profundidade de um sentido com persistência do sentido oposto. | [`rust/src/ten_switch_census.rs`](../rust/src/ten_switch_census.rs#L3326-L3330) (e L1545–L1549) | [`coverage.cjs`](coverage.cjs) + [`detours.json`](detours.json) + [`transport.cjs`](transport.cjs) retêm e validam uma **testemunha individual** persistente no mesmo sentido em todas as `1.218/1.218` órbitas de $k = 10, s = 0$ (`depth10 = {"3": 1218}`) e em todas as `1.895` órbitas de $k = 7..10$. | **Zero** (tanto a afirmação quantitativa de profundidade 3 quanto a existência para o Teorema A permaneceram verdadeiras). |
| **2** | **Lacuna de auditoria Two-Star nos 40 domínios grandes em `review/`:** a versão inicial de `review/domains.cjs` só chamava `checkStar()` sobre `low.json` ($k=4..6$), e `if (d.masks)` em `review/transport.cjs` pulava silenciosamente os 12 domínios de `SEVEN_COVERAGE.json` e `NINE_BRIDGE_CENSUS_RESULTS.json` (onde as máscaras ficam em `d.star.weak_masks`). | [`review/domains.cjs`](domains.cjs), [`review/transport.cjs`](transport.cjs) | `checkStar()` em `review/domains.cjs` foi unificada para ambos os esquemas e executada sobre **todos os 40/40 domínios grandes** (`1.642` modelos, `14.215` máscaras, folga mínima `+1`), com 2 controles negativos novos sobre `checkStar()`. | **Zero** nos certificados históricos (40/40 válidos); fechou lacuna real no auditor independente `review/`. |
| **3** | **Controle negativo de pivô restrito a helper inline:** `invalid pivot` em `review/transport.cjs` só exercitava um `verifyPivot` local, não `validate()`. | [`review/transport.cjs`](transport.cjs#L153-L157) | Adicionado controle negativo `corrupted route step in validate` diretamente sobre `validate()`. | **Zero** nos certificados; fortaleceu a validação negativa. |
| **4** | **Portabilidade PowerShell 5.1 em `review/reproduce.ps1`:** uso de `$si.ArgumentList` e `pwsh` falhava em Windows PowerShell 5.1. | [`review/reproduce.ps1`](reproduce.ps1#L13-L20) | Adicionado fallback automático para `$si.Arguments` e detecção `pwsh` / `powershell`. | **Zero** na matemática; assegurou reprodução 100% funcional em PowerShell 5.1. |
| **5** | **Transição de fase em $s = 1$ ($k \ge 9$):** ao contrário de $k \in \{7, 8\}$ (onde 100% de $s \ge 1$ fecha em suporte puro $P$), `S1-A` e `S1-B` caem para $\max\Omega = 2$ para todo $k \ge 9$. | [`TEN_SWITCH_AND_KPS_COROLLARY.md`](../TEN_SWITCH_AND_KPS_COROLLARY.md) §1.2 | Documentado explicitamente e fechado 100% em $k = 9, 10$ via Two-Star em domínio único `(v_0, R_2)` (folgas `+5, +7, +7, +9`). | **Zero** para $\beta \le 10$ (exige cautela apenas caso se tente estender $s \ge 1$ a $k \ge 11$ sem Two-Star). |

---

## 6. Controles Negativos, Recursos, Retomada e Manifesto de Integridade

### 6.1 Controles Negativos (7/7 Rejeições Confirmadas)

| # | Mutação injetada em cópia do certificado | Verificador | Motivo esperado de rejeição | Resultado |
|---:|---|---|---|---|
| 1 | `omitted orbit`: remoção de uma órbita dura de $k = 10$ | [`transport.cjs`](transport.cjs) (`assertSameInventory`) | `/omitted orbit/` | **REJEITADO (PASS)** |
| 2 | `changed mask`: inversão do bit 0 na máscara de unitários | [`transport.cjs`](transport.cjs) (`exactMask`) | `/singleton mask/` | **REJEITADO (PASS)** |
| 3 | `invalid pivot`: troca do pivô legal pelo vértice adjacente `p[1]` | [`transport.cjs`](transport.cjs) (`verifyPivot`) | `/invalid pivot/` | **REJEITADO (PASS)** |
| 4 | `corrupted route step in validate`: troca dos dois primeiros vértices de `route[1]` | [`transport.cjs`](transport.cjs) (`validate`) | `/path support\|invalid pivot/` | **REJEITADO (PASS)** |
| 5 | `auxiliary collision`: duplicação de incidência em `singles_l` | [`transport.cjs`](transport.cjs) (`disjoint`) | `/auxiliary incidence collision/` | **REJEITADO (PASS)** |
| 6 | `insufficient Dirac slack`: esvaziamento de `singles_l/singles_r/pairs` em máscara de $k = 10$ | [`domains.cjs`](domains.cjs) (`checkStar`) | `/insufficient Dirac slack/` | **REJEITADO (PASS)** |
| 7 | `same-gap boundary pair`: inserção do par proibido `[40+i, 50+i]` na mesma lacuna | [`domains.cjs`](domains.cjs) (`checkStar`) | `/same-gap boundary pair/` | **REJEITADO (PASS)** |

### 6.2 Ambiente, Tempos, Memória e Retomada de Execuções Longas

- **Versões auditadas:** `rustc 1.100.0 (0ef1bc386 2026-11-09)`, `cargo 1.100.0 (3acc79c0c 2026-11-05)`, `Node.js v22.19.0`, `Lean 4 v4.35.0`, Windows PowerShell 5.1.
- **Execução completa de [`review/reproduce.ps1`](reproduce.ps1)** (regeneração independente + comparação de digests + transporte + domínios, total `63,97 s`, gravado em [`review/resources.json`](resources.json)):

| Etapa | Tempo (s) | Pico de Memória (MB) | Tipo de operação |
|---|---:|---:|---|
| `rustc` (`review/seams.rs -O`) | 4,22 | 10,4 | Compilação do segundo gerador |
| `all mask classes k=2..10` (`206` partições, 4,05 bi pares) | 3,94 | 18,9 | **Regeneração independente do censo** |
| `all labelled masks k=2..7` (`252` partições sem poda) | 1,29 | 6,4 | **Regeneração independente sem poda** |
| `census, stages, directions` (`coverage.cjs`) | 26,90 | 210,7 | Verificação de cobertura, Stage (c)/(d) e BFS esgotadas |
| `small residual inputs` (`low-jobs.cjs`) | 0,64 | 88,1 | Extração dos resíduos de $k = 4..6$ |
| `compile small certificate producer` (`review/low.rs`) | 9,57 | 10,5 | Compilação do produtor de $k = 4..6$ |
| `small residual proofs` (`low-certificates`) | 9,25 | 12,8 | Geração de certificados `low.json` ($k = 4..6$) |
| `historical predicates on every residual key` | 2,52 | 12,3 | Comparação observacional por chave residual |
| `compare post-circuit key sets` (`compare.cjs`) | 0,45 | 87,9 | Comparação de 206/206 digests SHA-256 pós-circuito |
| `mixed lengths and mutations` (`transport.cjs`) | 3,98 | 140,6 | **Verificação de certificados** + 14.008 modelos + 5 neg. |
| `length-domain coverage` (`domains.cjs`) | 1,20 | 143,1 | **Verificação de certificados** + 40 domínios Two-Star + 2 neg. |

- **Verificações históricas adicionais executadas nesta auditoria:**
  - Todos os **27 / 27** verificadores históricos `verify-*.cjs` na raiz do repositório: **PASS** (incluindo `verify-ten-switch.cjs` `2,37 s`, `verify-nine-bridge.cjs` `0,97 s`, `verify-eight-bridge.cjs` `0,51 s`, `verify-seven-coverage.cjs` `8,31 s`, `verify-kps-exact.cjs` `1,07 s`, `verify-kps-odd.cjs` `0,92 s`, `verify-kps-even.cjs` `0,26 s`, `verify-kps-descent.cjs` `0,74 s`).
  - Suíte completa Rust (`cargo test --locked --offline`): **64 passed, 0 failed** (`51,09 s`).
  - Módulos Lean 4 (`verify-c4.ps1`, 13 módulos auxiliares de $C_4$): **13 / 13 PASS** (Lean `v4.35.0`, sem `sorry`, todos os teoremas exportados dependendo exclusivamente dos axiomas padrão `[propext, Classical.choice, Quot.sound]`: `Kazazi.survivingCuts`, `Kazazi.C4.live_bound`, `Kazazi.C4.no_balanced_one`, `Kazazi.C4.seam_budget`, `Kazazi.C4.connected_of_hamiltonian`, `Kazazi.C4.common_neighbor_cases`, `Kazazi.C4.upper_three`, `Kazazi.C4.no_direct`, `Kazazi.C4.no_common_regular`, `Kazazi.C4.distance_exactly_three`, `Kazazi.C4.Growing.surviving_pairs`).
- **Retomada em caso de interrupção:** `seams.rs` grava cada partição `k{k}-m{m}.txt` em arquivo temporário `.part`, dá `flush()`, e faz `fs::rename(tmp, file)` atômico. Ao relançar `reproduce.ps1` com o mesmo `-WorkDir`, toda partição já concluída (`file.exists()`) é pulada automaticamente e o censo retoma exatamente da próxima máscara pendente.

### 6.3 Manifesto de Entradas e Saídas (SHA-256)

| Arquivo | Bytes | SHA-256 | Papel |
|---|---:|---|---|
| `review/MANUSCRITO.md` | 11.359 | `579ebb4799827a786509463937eb25efffa552b4cc8ddba0ca8cbc0d20cbd5c6` | Manuscrito autônomo |
| `review/TRANSPORTE.md` | 9.827 | `57abb2684f05c20c1343c931512ef34db3769fbdbaeb016867ec371e192b4fa0` | Teorema de transporte |
| `review/seams.rs` | 9.884 | `06ef079791f91e403822126ae2d89587000875546e8c16de0991608e90db6e4e` | Segundo gerador independente |
| `review/low.rs` | 3.187 | `6ac82b0082f5e1feb1c5f5028d493c1f52c97b8b8ab82370c8ba05add9f5df73` | Certificados $k=4..6$ + comparador |
| `review/low-jobs.cjs` | 1.084 | `29186f7f70c7a6b9be30a0192b61bb3bf0e963268e70eb94b5a4fa375e3cd1ac` | Extrator de resíduos $k=4..6$ |
| `review/coverage.cjs` | 11.634 | `dde29caa3aafc0fdcacd252464a29ff6b46abbee8bcd980031f13014aaeec78c` | Auditor de cobertura/estágios |
| `review/compare.cjs` | 533 | `60d23cfbf8dfd6faefe3a8578d541bc60c1f47e41f1eafc217e31d0e6814015a` | Comparador de 206 digests pós-circuito |
| `review/domains.cjs` | 8.745 | `c28d714e499e37d7d2e30afcfbe44cc5c4431cd3e3e75a00bd7be5bcc5cf4e6e` | Auditor de domínios e 56 Two-Star |
| `review/transport.cjs` | 10.038 | `782c16adffafa6ff95ab121bb1b26c3eb67859c17ff358c49b419136420a18b2` | Auditor de transporte + 5 neg. |
| `review/reproduce.ps1` | 4.184 | `39de8a8a70427e68aec7e2302420f7f46108ce04f7284c8312ac1cd0a18c8f0b` | Orquestrador reproduzível |
| `review/coverage.json` | 113.222 | `d09b08a1ecf4b766a16d9c631313f5f448ccd2f1cf5f66d93ed463223eaaabad` | Saída de cobertura & digests |
| `review/detours.json` | 948.253 | `b96217846c6a672e4a8c1be69a0bdb1d8b1dacbc79fc1c5bd49aed8b75787536` | 1.895 desvios persistentes individuais |
| `review/low.json` | 174.792 | `2ebedcf098869f607b026957305b9be8adc705bce24e84348aad1451a81e90e2` | Certificados $k = 4..6$ (29 domínios) |
| `review/domains.json` | 3.508 | `497cfa3d55941d173954f67707c4f5e56b98ecad0c332828f851bbea4b0e0273` | Saída de domínios + `largeStarAudit` |
| `review/transport.json` | 255 | `eca3fe22ab2e2b0556631de0f48883ada1b0c081b54be22889d64845257b3e4c` | Saída de transporte + 5 neg. |
| `review/resources.json` | 1.553 | `8fa7541b0710630c4cadc16f7dcec142c6b0863960d62d06cc302367480c2cf4` | Tempos e pico de memória |
| `FOUR_SWITCH_CERTIFICATES.json` | 96.508 | `bf0f4c34d5d43a9d31a1132fe34fe0fd9835f0a70b6e246c3c28fd9120d03f10` | Entrada histórica ($k=4$) |
| `FIVE_SWITCH_CERTIFICATES.json` | 563.015 | `e0284412df2fdc6130cdacd1e5732ba75d0e5c78edb1948e1ea5896783967a4c` | Entrada histórica ($k=5, s=0$) |
| `FIVE_SWITCH_SHARED_CERTIFICATES.json` | 697.210 | `309c054e647fed8da2a028b3b18051960e4395c6301cb277eecc937d2704a4ce` | Entrada histórica ($k=5, s\ge 1$) |
| `SIX_SWITCH_TWO_STEP_CERTIFICATES.json` | 1.470.616 | `28317ea4d470636368abdcacce04f8b406f158e10aa53a64cdc3be396e7dc106` | Entrada histórica ($k=6, s=0$) |
| `SIX_SWITCH_SHARED_CERTIFICATES.json` | 34.640 | `6fd3bfcf126aee00efd45ece245e5a58f43b7bfba7ff709b0de63a85fef762a6` | Entrada histórica ($k=6, s\ge 1$) |
| `SEVEN_COVERAGE.json` | 2.768.641 | `07db6427225877c67d386266ec529639c1ecae41d0e08237caed8a4707c86445` | Entrada histórica ($k=7$) |
| `EIGHT_BRIDGE_PROBE_RESULTS.json` | 87.094 | `4299a644d0069acabdcdada24165a203c6aaea9171ad04edb5208b85f8a34b13` | Entrada histórica ($k=8, s=0$) |
| `NINE_BRIDGE_CENSUS_RESULTS.json` | 1.617.192 | `f803f669f17fcbd0361b32d649b86f40723bde82426f77482954bf5c7bf59de1` | Entrada histórica ($k=9, s=0$) |
| `TEN_SWITCH_CENSUS_RESULTS.json` | 18.286.520 | `5bd4c22367aefe35a1f52d9948be7db0776ed45c692b67c38dc410b9bf2fe317` | Entrada histórica ($k=10$ + $s\ge 1$ + $R_8..R_{10}$) |
| `KPS_ODD_CERTIFICATES.json` | 191.487 | `89c6a8bc92aa83a6cebf6db12e61ac1896c0dd1d2744f02738af896d4b158922` | Regressão global (ímpar) |
| `KPS_EXACT_CERTIFICATES.json` | 60.509 | `e8ac5a2989e719990ca6e83dcffa14983ec66c8cc79d0a3730d1da91969b6a81` | Regressão global (par exato) |

### 6.4 Comandos de Reprodução

```powershell
# 1. Regeneração independente do censo + verificação integral + controles negativos (~64s)
cd kazazi-backbite-reconfig
powershell -NoProfile -ExecutionPolicy Bypass -File review/reproduce.ps1

# 2. Auditoria completa incluindo todos os 27 verify-*.cjs, 64 testes Rust e reexecução histórica
powershell -NoProfile -ExecutionPolicy Bypass -File review/reproduce.ps1 -Historical

# 3. Verificação opcional dos 13 módulos Lean 4 auxiliares de C4 (fora da cadeia crítica)
powershell -NoProfile -ExecutionPolicy Bypass -File review/reproduce.ps1 -Lean
```
