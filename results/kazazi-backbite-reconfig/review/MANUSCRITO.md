# Conectividade dos caminhos hamiltonianos sob a condição de Dirac

**Resultado.** Num grafo simples finito de ordem positiva \(n\) e grau mínimo \(\delta\ge\lceil n/2\rceil\), quaisquer dois caminhos hamiltonianos estão ligados por backbites. A parte global da prova é a implicação analítica abaixo. Sua hipótese é um teorema local com prova assistida por computador. O suplemento dá a representação, os lemas dos filtros, os domínios infinitos, os certificados e os comandos de verificação. [Auditoria local](AUDITORIA_LOCAL.md) · [Transporte](TRANSPORTE.md)

## 1. Estados e hipótese local

Um estado é um caminho hamiltoniano não orientado, identificado com a lista dos seus vértices até reversão ou, equivalentemente, com seu conjunto de arestas. Na lista \(p_1,\ldots,p_n\), um backbite na ponta \(p_1\) escolhe \(3\le j\le n\) com \(p_1p_j\in G\), insere essa aresta e apaga \(p_{j-1}p_j\). O resultado começa por \(p_{j-1},\ldots,p_1,p_j\). A outra ponta pode ser ativada invertendo a lista. O pivô \(p_n\) é permitido. A operação inversa usa o mesmo pivô. Estas são as convenções de Kazazi na definição de \(R(G)\) e na Conjectura 7.8. Para grau mínimo inteiro, a condição \(\delta\ge n/2\) do enunciado coincide com a usada aqui. [Kazazi, §§1 e 7, versão 1](https://arxiv.org/html/2610.05068v1)

Um 2-fator é um subgrafo gerador de grau dois em cada vértice. Para dois 2-fatores \(S,T\), ponha \(\beta(S,T)=|E(S)\setminus E(T)|\). Eles têm \(n\) arestas, logo a expressão é simétrica e satisfaz a desigualdade triangular. Escreva \(b_T(A)=|E(A)\setminus E(T)|\) para um caminho \(A\). Apagar uma aresta de um ciclo hamiltoniano dá uma **abertura**.

**B1.** Todas as aberturas de um mesmo ciclo estão ligadas. Na abertura que omite \(xy\), ative \(x\) em \(y\). Entra \(xy\) e sai a outra aresta incidente a \(y\) no ciclo. Isso desloca a abertura uma posição e pode ser iterado.

**B2.** Para \(n\ge3\), de qualquer caminho \(A=p_1\ldots p_n\) chega-se em até um backbite a uma abertura de um ciclo \(K\) com \(|K\setminus A|\le2,\ |A\setminus K|\le1\); usamos as mesmas letras para os conjuntos de arestas. Se \(p_1p_n\in G\), feche diretamente. Caso contrário, nas \(n-1\) posições \(i=2,\ldots,n\) as condições \(p_1p_i\in G,\ p_{i-1}p_n\in G\) somam \(d(p_1)+d(p_n)\ge n\) incidências. Uma posição satisfaz ambas. As posições de borda exigiriam \(p_1p_n\), logo o pivô \(p_i\) é legal. A nova ponta \(p_{i-1}\) fecha em \(p_n\). O fecho especifica o ciclo do qual o caminho é uma abertura.

**Teorema A (base computacional).** Para \(n\ge3\), sob a mesma condição de grau e para quaisquer ciclos hamiltonianos \(H,C\) com \(\beta(H,C)\le10\), quaisquer aberturas prescritas dos dois ciclos estão em uma mesma componente de \(R(G)\). As seções 2–5 provam que A implica o resultado em ambas as paridades.

## 2. Encontrar uma modificação com ganho

Seja \(k=\beta(H,C)>10\). Pinte \(H\setminus C\) de vermelho e \(C\setminus H\) de azul. Em cada vértice há o mesmo número de incidências de cada cor. Emparelhar as incidências das duas cores decompõe as arestas em trilhas fechadas alternantes sem repetição de arestas. Havendo uma trilha fechada alternante de quatro ou seis arestas distintas, troque nela \(s=2\) ou \(3\) vermelhas pelas \(s\) azuis. O grau permanece dois, inclusive em um vértice visitado duas vezes. O ganho de arestas do alvo é \(s\). Os \(s\) cortes no ciclo deixaram \(s\) caminhos, contando os isolados, logo o 2-fator obtido tem no máximo \(s\) componentes.

Sem tal trilha, um circuito da decomposição tem pelo menos oito arestas (duas seriam a mesma aresta física nas duas cores). Leia sete arestas distintas a partir de uma vermelha, com vértices \(v_1,\ldots,v_8\). Procure uma janela de cinco arestas começando em \(v_1\) ou \(v_3\) e com pontas distintas. Se \(v_1=v_6\) e \(v_3=v_8\), inverta o trecho fechado de cinco arestas de \(v_1\) a \(v_6\). As cores continuam alternando e a terceira posição passa a \(v_4\ne v_3=v_8\). Temos assim uma janela \(u,v,w,x,y,z\) com \(u\ne z\). Esse argumento permite repetições internas.

Forme \(D=H-\{uv,wx,yz\}+\{vw,xy\}\). Na janela, cada ocorrência interna perde e ganha uma incidência. As únicas exceções líquidas são as duas pontas de grau um. Portanto \(D\) consiste de um caminho \(L\) de \(z\) a \(u\) e ciclos acompanhantes. O número de componentes é no máximo três, pois as três remoções deixam três componentes antes das inserções. Todas as arestas comuns continuam presentes e duas azuis entraram.

## 3. Fecho, inclusive para o caminho de uma aresta

Considere primeiro um caminho de \(z\) a \(u\) com pelo menos três vértices. Se \(uz\in G\), insira \(uz\). Caso contrário oriente o caminho de \(z\) a \(u\), acrescente o sucessor **virtual** \(\sigma(u)=z\) e oriente cada ciclo. A permutação assim obtida dá
\[
 |N(u)\cap \sigma^{-1}(N(z))|\ \ge\ d(u)+d(z)-(n-1)\ \ge 1.
\]
De fato a posição \(u\) falta nos dois conjuntos, pelos laços \(uu,zz\). Para um encontro \(j\), escreva \(\ell=\sigma(j)\). Como \(uz\) falta, \(j\ne z,\ \ell\ne u\), e os laços excluem \(j=u,\ell=z\). A aresta \(j\ell\) é física. Corte-a e insira \(uj,z\ell\). No caminho os arcos restantes \(z\ldots j,\ell\ldots u\) fecham juntos. Num ciclo o caminho \(\ell\ldots j\) fecha através de \(L\). Uma inserção já presente no caminho exigiria \(\ell=u\) ou \(j=z\), e em componentes distintas ambas são novas. Obtemos grau dois sem aumentar componentes, ao custo de no máximo uma aresta do alvo.

Se \(L=zu\), escolha no ciclo gerador \(C\) uma aresta \(sh\) saindo de \(\{u,z\}\), \(s\) no par e \(h\) em um ciclo acompanhante \(Q\). Em \(h\) existe \(hb\in Q\setminus C\), pois \(C\) já usa \(sh\). Troque \(hb\) por \(sh\). Da outra ponta de \(L\) percorremos a aresta até \(s\), depois \(sh\) e todo \(Q-hb\) até \(b\). O caminho agora tem \(2+|Q|\ge5\) vértices e há uma componente a menos. \(sh\) acrescentou uma terceira aresta nova do alvo, pois \(D\) já continha \(H\cap C\). Aplique o fecho precedente às pontas reais do caminho longo. Conservam-se pelo menos duas unidades de ganho. Isso funciona para toda janela admissível.

## 4. Reconexão sob uma única condição de grau

Fixe o alvo \(C\). Num 2-fator \(T\) com pelo menos duas componentes, escolha \(vw\in C\) entre ciclos distintos \(P,Q\). Escolha \(va\in P\setminus C,\ wb\in Q\setminus C\), possíveis porque o alvo usa \(vw\). Oriente para que \(\rho(a)=v,\rho(w)=b\), onde \(\rho\) é o sucessor nos ciclos. Ponha \(Y=\rho(N(a))\cap N(b)\). Se \(y\in Y\), temos \(ax,by\in G\), \(x=\rho^{-1}(y)\). São as religações das Figuras 2–3 do Lema 3 de Kleer, Patel e Stroh. Aqui basta que a distância ao alvo seja não crescente. O caso de igualdade no grau requer examinar o encontro vazio. [Kleer–Patel–Stroh, Lema 3, pp. 7–9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p29/pdf/#page=7)

| Posição | Remover | Inserir | Queda no número de ciclos |
|---|---|---|---:|
| \(y=\rho(v)\) | \(vy,wb\) | \(yb,vw\) | 1 |
| \(y=w\) | \(av,xw\) | \(ax,vw\) | 1 |
| \(y=a\) ou \(\rho(b)\) | \(av,wb\) | \(ab,vw\) | 1 |
| Outra posição em \(P\) ou \(Q\) | \(av,wb,xy\) | \(vw,ax,by\) | 1 |
| Posição em terceiro ciclo | \(av,wb,xy\) | \(vw,ax,by\) | 2 |
| \(Y=\varnothing\) | \(av,wb\) | \(aw,bv\) | 1 |

Nas três primeiras linhas duas arestas cruzadas fecham os dois caminhos obtidos por corte. Na terceira, \(ab\) é \(by\) ou \(ax\). No caso ordinário \(y=v,b\) exigiria um laço. As outras coincidências com \(a,v,w,b\), ou a presença de \(ax,by\) em \(T\), dariam uma das posições especiais. Em \(P\), \(xa\) une \(v\ldots x\) a \(y\ldots a\); \(yb,wv\) fecham através de \(b\ldots w\). Em \(Q\), \(by\) une \(b\ldots x\) a \(y\ldots w\); \(xa,vw\) fecham através de \(P\). Num terceiro ciclo o caminho \(y\ldots x\) entra entre \(b\) e \(a\). Em todas essas linhas entra \(vw\) e sai no máximo uma aresta do alvo.

Se \(Y\) é vazio, \(d(a)+d(b)\le n\). Dirac força \(n\) par, ambos os graus iguais a \(n/2\) e os conjuntos complementares. Para cada \(j\) vale
\[
 {\bf1}_{aj\in G}+{\bf1}_{b\rho(j)\in G}=1 .
\]
Em \(j=a\) obtemos \(bv\), em \(j=w\) obtemos \(aw\). Ambas as arestas cruzam as componentes e fecham os caminhos de \(v\) a \(a\) e de \(b\) a \(w\). As duas arestas perdidas estão fora do alvo. Assim cada linha preserva ou diminui \(\beta(\cdot,C)\). Refaça as escolhas após cada operação. De \(t\) componentes chega-se a um ciclo \(J\) em no máximo \(t-1\) operações, cada qual com até três remoções.

## 5. Orçamentos e indução

Denote por \(T\) o 2-fator antes da reconexão, por \(r=\beta(H,T)\) os cortes efetivos e por \(g=k-\beta(T,C)\) o ganho líquido. A tabela usa cotas para os cortes efetivos porque um fecho pode restaurar uma aresta.

| Ramo | \(r\) | \(t\) | \(g\) | \(r+3(t-1)\) |
|---|---:|---:|---:|---:|
| Circuito curto | \(s\) | \(\le s\) | \(s\) | \(\le 5\) para \(s=2\), \(\le9\) para \(s=3\) |
| Janela, fecho direto | \(\le3\) | \(\le3\) | \(\ge2\) | \(\le9\) |
| Janela, fecho por recolagem | \(\le4\) | \(\le3\) | \(\ge1\) | \(\le10\) |
| Alongamento, fecho direto | \(\le4\) | \(\le2\) | \(\ge3\) | \(\le7\) |
| Alongamento, fecho por recolagem | \(\le5\) | \(\le2\) | \(\ge2\) | \(\le8\) |

Portanto \(\beta(H,J)\le10\) e \(\beta(J,C)\le k-g<k\). Por indução forte, ligue as aberturas prescritas quando \(k\le10\) por A. Para \(k>10\), fixe uma abertura de \(J\). A liga a abertura prescrita de \(H\) à abertura escolhida de \(J\); a indução em \(\beta(J,C)\) liga **essa mesma abertura** à prescrita de \(C\). Para dois caminhos originais, aplique B2 a cada um e inverta o possível backbite final após ligar as aberturas. Os 2-fatores desconexos serviram apenas para construir o ciclo do salto.

Em ordem um há um único caminho até reversão (a hipótese de grau já é impossível). Em ordem dois a hipótese exige \(K_2\), que também tem um único caminho. Em ordem três B1 e B2 já se aplicam. Se se adota o grafo vazio e o caminho vazio, o enunciado para dois caminhos prescritos nessa convenção é imediato.

## 6. Fechamento da hipótese local

A redução em blocos e o verificador de costuras dão um objeto físico de uma única partição para cada par com \(2\le k\le10\), uma vez fixadas as coordenadas de \(H\). O filtro de duas rotações, o fecho por uma rotação e o filtro de circuito simples implicam a existência de um certificado por seus lemas gerais. Para todo objeto restante, uma rota, uma ponte ou uma família de duas estrelas com orçamento estrito foi certificada. As simetrias transportam também os comprimentos e a orientação da rota; os domínios de cada resíduo cobrem todos os comprimentos. Em cada aplicação local ou há conexão direta, ou os pares intermediários têm distância **estritamente inferior a \(k\)**. Para \(k=0\) vale B1; \(k=1\) é impossível, pois a aresta inserida precisaria repor as mesmas duas incidências. Assim a indução finita termina antes de qualquer recurso à descida global. Os certificados e as provas dos lemas de transporte e contagem completam A como resultado computacional. [Auditoria e mapa de dependências](AUDITORIA_LOCAL.md) · [Lema de transporte](TRANSPORTE.md)

