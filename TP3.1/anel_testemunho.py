# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3

    from sfots import declare, variaveis, init, trans, pedir, entrar, sair, passar, erro, seguranca, transicoes
    from kinduction import kinduction, apresenta_traco
    from pdr_anel import verifica_pdr
    from interpolantes import itp_spacer, verifica_interpolantes, verifica_certificado
    from invariantes import verifica, verifica_invariante
    from bmc import bmc
    from comparacao import comparacao


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3

    ## Exercício 1 — Exclusão mútua num anel com testemunho

    Neste exercício pretende-se verificar a segurança de um sistema constituído por $N$ processos organizados em anel, cujo acesso à secção crítica é controlado pela posse de um testemunho.

    O objetivo é garantir que nunca existem dois processos simultaneamente na secção crítica, utilizando diferentes técnicas de verificação formal.

    Para tal, será construído um SFOTS proposicional em Z3, sobre o qual serão aplicados os algoritmos de verificação estudados.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 1 — Construção do SFOTS

    Nesta alínea pretende-se construir um SFOTS proposicional que represente o comportamento de $N$ processos organizados em anel.

    A implementação encontra-se no ficheiro `sfots.py`.

    ### Variáveis de estado

    Cada processo $i$ possui três variáveis booleanas:

    - $w_i$: indica se o processo está à espera;
    - $c_i$: indica se o processo está na secção crítica;
    - $t_i$: indica se o processo possui o testemunho.

    A função `declare(k, n)` organiza estas variáveis num dicionário constituído por três listas. Assim, cada estado é representado por $3N$ variáveis booleanas.

    ### Estado inicial

    Inicialmente, todos os processos estão inativos e apenas o processo 0 possui o testemunho.

    A condição inicial é implementada na função `init`:

    $$
    I(s)=t_0\land
    \bigwedge_{i=0}^{N-1}(\neg w_i\land\neg c_i)
    \land\bigwedge_{i=1}^{N-1}\neg t_i
    $$

    ### Relação de transição

    Foram implementadas as quatro ações definidas no enunciado:

    | Transição | Condição necessária | Alterações |
    |---|---|---|
    | `pedir` | Processo inativo | Passa a estar à espera. |
    | `entrar` | Processo à espera e com testemunho | Entra na secção crítica. |
    | `sair` | Processo na secção crítica | Passa a inativo e entrega o testemunho ao próximo processo. |
    | `passar` | Processo inativo com testemunho | Entrega o testemunho ao próximo processo. |

    O processo seguinte é determinado por $j=(i+1)\bmod N$.

    A função auxiliar `atualiza` permite alterar apenas as variáveis afetadas por cada ação, mantendo as restantes inalteradas.

    A função `transicoes` reúne todas as ações possíveis, enquanto `trans` constrói a relação de transição através da sua disjunção.

    $$
    T(s,s')=\bigvee_{i=0}^{N-1}
    (pedir_i\lor entrar_i\lor sair_i\lor passar_i)
    $$

    ### Propriedade de segurança

    Um estado de erro corresponde à existência de dois processos simultaneamente na secção crítica:

    $$
    E(s)=\bigvee_{i<j}(c_i\land c_j)
    $$

    A propriedade de segurança corresponde à negação desta condição:

    $$
    P(s)=\neg E(s)
    $$

    Estas condições são implementadas nas funções `erro` e `seguranca`, respetivamente.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes

    Para verificar o funcionamento do SFOTS, considera-se um sistema com três processos.

    Inicialmente, constrói-se um traço que executa as quatro ações do sistema:

    `pedir(0) → entrar(0) → sair(0) → passar(1)`

    Este teste permite observar o estado inicial, as alterações das variáveis e a circulação do testemunho entre os processos.
    """)
    return


@app.cell
def _():
    _states = [declare(i, 3) for i in range(5)]

    _solver = z3.Solver()

    _solver.add(init(_states[0]))

    _solver.add(pedir(_states[0], _states[1], 0))
    _solver.add(entrar(_states[1], _states[2], 0))
    _solver.add(sair(_states[2], _states[3], 0))
    _solver.add(passar(_states[3], _states[4], 1))

    # Confirma que as ações pertencem à relação de transição
    for _i in range(4):
        _solver.add(trans(_states[_i], _states[_i + 1]))

    _resultado = _solver.check()

    print("Resultado:", _resultado)

    if _resultado == z3.sat:

        apresenta_traco({
            "states": _states,
            "modelo": _solver.model()
        })
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    De seguida, verifica-se se o modelo impede a execução de ações quando as respetivas condições não são satisfeitas. Verifica-se também se o estado inicial respeita a propriedade de segurança.
    """)
    return


@app.cell
def _():
    _s, _p, _q = [declare(i, 3) for i in range(3)]

    _testes = {
        "Estado inicial de erro":
            z3.And(init(_s), erro(_s)),

        "Entrar sem estar à espera":
            z3.And(init(_s), entrar(_s, _p, 0)),

        "Entrar sem testemunho":
            z3.And(
                init(_s),
                pedir(_s, _p, 1),
                entrar(_p, _q, 1)
            ),

        "Passar sem testemunho":
            z3.And(init(_s), passar(_s, _p, 1))
    }

    for _nome, _formula in _testes.items():

        print(_nome, ":", verifica(_formula))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Análise dos resultados

    No primeiro teste, obteve-se `sat`, confirmando que a sequência de transições definida é possível.

    Observa-se que o processo 0 começa por pedir acesso à secção crítica, entra e, posteriormente, sai, entregando o testemunho ao processo 1. Este entrega-o ao processo 2 através da transição `passar`.

    Em todos os estados do traço existe apenas um testemunho e a propriedade de segurança é respeitada, como indica o resultado `Seguro: True`.

    No segundo teste, todas as verificações devolveram `unsat`, confirmando que o estado inicial é seguro e que não é possível executar as ações consideradas sem satisfazer as respetivas condições.

    ### Conclusão

    Os resultados confirmam que o SFOTS apresenta o comportamento esperado nas situações testadas. No entanto, estes testes não são suficientes para demonstrar a segurança do sistema para todas as execuções possíveis.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2 — Verificação através de k-indução

    Nesta alínea pretende-se demonstrar que a técnica de k-indução utilizada no TP2 falha para valores pequenos de $k$, mesmo considerando traços simples.

    Para tal, adaptou-se a função `kinduction` do trabalho anterior, substituindo a utilização do PySMT pela utilização direta do Z3.

    ### Caso base

    O caso base procura um estado de erro acessível a partir do estado inicial em menos de $k$ transições.

    Para cada $j\in\{0,\ldots,k-1\}$, verifica-se a satisfabilidade da fórmula:

    $$
    I(s_0)\land
    \bigwedge_{i=0}^{j-1}T(s_i,s_{i+1})
    \land E(s_j)
    $$

    Se todas as verificações devolverem `unsat`, não existe um erro acessível dentro do limite considerado.

    ### Passo indutivo

    No passo indutivo assume-se que os primeiros $k$ estados satisfazem a propriedade de segurança e procura-se uma violação no estado seguinte.

    $$
    \bigwedge_{i=0}^{k-1}P(s_i)
    \land
    \bigwedge_{i=0}^{k-1}T(s_i,s_{i+1})
    \land E(s_k)
    $$

    Ao contrário do caso base, não é imposta a condição inicial no primeiro estado.

    ### Traços simples

    Um traço simples é um traço em que não existem estados repetidos.

    Para garantir esta condição, foi implementada a função `diferentes`, que verifica se pelo menos uma variável possui valores diferentes entre dois estados.

    Quando o argumento `simples` é verdadeiro, acrescenta-se ao passo indutivo a restrição:

    $$
    \bigwedge_{0\leq i<j\leq k}s_i\neq s_j
    $$

    A implementação encontra-se no ficheiro `kinduction.py`.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes

    Para analisar o comportamento da k-indução, consideram-se sistemas com $N\in\{2,3,4\}$ processos e valores de $k$ entre 1 e 5.

    Comparam-se os resultados obtidos com e sem a restrição de traços simples.
    """)
    return


@app.cell
def _():
    resultados_kinduction = []

    for _n in [2, 3, 4]:

        for _k in range(1, 6):

            _normal = kinduction(_n, _k, simples=False)
            _simples = kinduction(_n, _k, simples=True)

            resultados_kinduction.append({
                "N": _n,
                "k": _k,
                "Caso base": str(_normal["base"]),
                "Passo indutivo": str(_normal["passo"]),
                "Traços simples": str(_simples["passo"])
            })

    _linhas = [
        "| N | k | Caso base | Passo indutivo | Traços simples |",
        "|---|---|---|---|---|"
    ]

    for _r in resultados_kinduction:

        _linhas.append(
            f"| {_r['N']} | {_r['k']} | "
            f"{_r['Caso base']} | "
            f"{_r['Passo indutivo']} | "
            f"{_r['Traços simples']} |"
        )

    mo.md("\n".join(_linhas))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Para compreender a falha do passo indutivo, apresenta-se um contraexemplo obtido para $N=2$ e $k=1$, considerando apenas traços simples.
    """)
    return


@app.cell
def _():
    contraexemplo = kinduction(2, 1, simples=True)

    print("Caso base:", contraexemplo["base"])
    print("Passo indutivo:", contraexemplo["passo"])

    apresenta_traco(contraexemplo)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Análise dos resultados

    Para todos os valores de $N$ e $k$ considerados,
    o caso base devolveu `unsat`, indicando que não
    foram encontrados erros acessíveis dentro dos
    limites considerados.

    O passo indutivo devolveu `sat` na maioria dos casos, tanto com como sem a restrição de traços simples.

    Para $N=2$ e $k=5$, tanto o caso base como o passo indutivo devolveram `unsat`, permitindo demonstrar a segurança do sistema para dois processos.

    ### Inacessibilidade do contraexemplo

    No sistema original são preservadas as seguintes propriedades:

    - Existe exatamente um testemunho;
    - Um processo na secção crítica possui necessariamente o testemunho;
    - Um processo não pode estar simultaneamente à espera e na secção crítica.

    O primeiro estado do contraexemplo não está sujeito à condição inicial do SFOTS. Assim, pode satisfazer a propriedade de segurança sem respeitar todas estas condições.

    A violação destas condições permite justificar por que motivo o contraexemplo obtido não é acessível a partir do estado inicial.

    ### Conclusão

    Os resultados demonstram que a k-indução pode falhar para valores pequenos de $k$, mesmo quando são considerados apenas traços simples.

    Esta falha não significa que o sistema seja inseguro, mas que a propriedade utilizada no passo indutivo não é suficientemente forte para excluir determinados estados inacessíveis.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3 — Verificação da segurança com PDR e interpolantes

    Nesta alínea pretende-se demonstrar a segurança do sistema através de dois algoritmos capazes de encontrar automaticamente invariantes indutivos: o PDR e o algoritmo de interpolantes e invariantes.

    ### PDR — Property Directed Reachability

    O PDR procura bloquear estados que podem conduzir a um estado de erro, construindo sucessivamente conjuntos de restrições, denominados frames.

    Quando dois frames consecutivos são iguais, é atingido um ponto fixo que permite obter um invariante indutivo.

    Foi reutilizada a implementação disponibilizada pelo docente no ficheiro `pdr_lia.py`, adaptando as variáveis inteiras da classe `CFA` para variáveis booleanas.

    Através da função `cria_cfa`, o SFOTS foi representado por três localizações:

    | Ramo | Comportamento |
    |---|---|
    | `system → anel` | Inicialização do sistema. |
    | `anel → anel` | Execução das transições do SFOTS. |
    | `anel → error` | Deteção de um estado de erro. |

    Manteve-se ativa a generalização dos lemas e desativou-se a projeção baseada em modelos, uma vez que o sistema é proposicional.

    Caso seja demonstrada a segurança do sistema, a função `verifica_pdr` devolve o invariante associado à localização `anel`.

    A implementação encontra-se no ficheiro `pdr_anel.py`.

    ### Interpolantes e invariantes

    Foi seguido o algoritmo apresentado na primeira parte do capítulo 4 dos apontamentos da unidade curricular.

    Consideram-se duas fórmulas:

    - $R_n$: representa as execuções de comprimento $n$ a partir do estado inicial;
    - $U_m$: representa as execuções de comprimento $m$ que conduzem a um estado de erro.

    Inicialmente, considera-se $n=m=0$, $R_0=I$ e $U_0=E$.

    Em cada iteração, verifica-se a satisfabilidade da fórmula:

    $$
    Q_{n,m}=R_n\land(X_n=Y_m)\land U_m
    $$

    Se esta fórmula for satisfazível, existe uma execução que conduz a um estado de erro.

    Caso contrário, calcula-se um interpolante $C$ que permite separar as duas fórmulas.

    O interpolante é calculado através da função `itp_spacer`, utilizando CHCs e considerando apenas as variáveis comuns às duas fórmulas.

    De seguida, verifica-se se o interpolante é preservado pela relação de transição.

    Caso não seja, a função `majorante` procura alargar o interpolante até obter uma fórmula indutiva.

    Se não for encontrado um majorante indutivo, aumenta-se alternadamente $n$ ou $m$ e repete-se o procedimento.

    A implementação encontra-se no ficheiro `interpolantes.py`.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Verificação independente

    Para confirmar a validade do invariante obtido pelo PDR, utiliza-se a função `verifica_invariante`, implementada no ficheiro `invariantes.py`.

    São verificadas três condições:

    | Condição | Significado | Fórmula submetida ao solver |
    |---|---|---|
    | Inicialização | O invariante é verdadeiro no estado inicial. | $I(s)\land\neg Inv(s)$ |
    | Preservação | O invariante mantém-se verdadeiro após qualquer transição. | $Inv(s)\land T(s,p)\land\neg Inv(p)$ |
    | Segurança | O invariante exclui os estados de erro. | $Inv(s)\land E(s)$ |

    Se todas as verificações devolverem `unsat`, o invariante constitui uma prova de segurança.

    No algoritmo de interpolantes e invariantes, utiliza-se também a função `verifica_certificado`, que verifica:

    - Se a fórmula obtida é preservada pelas transições;
    - Se contém os estados finais das execuções representadas por $R_n$;
    - Se não contém estados a partir dos quais se pode atingir um erro em $m$ transições;
    - Se não existem traços de erro de comprimento inferior a $n+m$.

    Estas condições permitem validar a prova de segurança obtida pelo algoritmo.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes

    #### Teste 1 — Cálculo de um interpolante

    Para validar o cálculo de interpolantes através de CHCs, consideram-se duas fórmulas incompatíveis:

    $$
    A=a\land b
    $$

    $$
    B=\neg b\land c
    $$

    Como $b$ é a única variável comum às duas fórmulas, espera-se obter um interpolante equivalente a $b$.

    Para verificar a sua validade, confirma-se que $A$ implica o interpolante e que este é incompatível com $B$.
    """)
    return


@app.cell
def _():
    _a, _b, _c = z3.Bools("a b c")

    _A = z3.And(_a, _b)
    _B = z3.And(z3.Not(_b), _c)

    _C = itp_spacer(_A, _B)

    print("Interpolante:", _C)

    print("A implica C:", verifica(_A, z3.Not(_C)))
    print("C e B:", verifica(_C, _B))
    print("C equivale a b:", verifica(z3.Xor(_C, _b)))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    #### Teste 2 — Verificação com PDR

    Considera-se um sistema com dois processos e executa-se o PDR para obter um invariante indutivo.

    O invariante encontrado é posteriormente submetido à verificação independente.
    """)
    return


@app.cell
def _():
    resultado_pdr = verifica_pdr(2)

    print("Resultado:", resultado_pdr["resultado"])
    print("Número de frames:", resultado_pdr["iteracoes"])

    if resultado_pdr["resultado"] == "safe":

        _inv = resultado_pdr["invariante"]

        print("\nInvariante obtido:")
        print(z3.simplify(_inv))

        print("\nVerificação independente:")

        _verificacao = verifica_invariante(2, _inv)

        for _nome, _valor in _verificacao.items():
            print(f"{_nome}: {_valor}")

        print(
            "\nInvariante válido:",
            all(_v == z3.unsat for _v in _verificacao.values())
        )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    #### Teste 3 — Verificação com interpolantes e invariantes

    Considerando igualmente um sistema com dois processos, executa-se o algoritmo de interpolantes e invariantes.

    Apresenta-se o invariante encontrado e realiza-se a verificação independente da fórmula e do certificado obtido.
    """)
    return


@app.cell
def _():
    resultado_itp = verifica_interpolantes(2)

    print("Resultado:", resultado_itp["resultado"])
    print("Iterações:", resultado_itp["iteracoes"])

    if resultado_itp["resultado"] == "safe":

        _inv = resultado_itp["invariante"]
        _certificado = resultado_itp["certificado"]

        print("\nInvariante obtido:")
        print(z3.simplify(_inv))

        print("\nn =", _certificado[1])
        print("m =", _certificado[2])

        print("\nVerificação do invariante:")

        _verificacao = verifica_invariante(2, _inv)

        for _nome, _valor in _verificacao.items():
            print(f"{_nome}: {_valor}")

        print("\nVerificação do certificado:")

        _validacao = verifica_certificado(2, _certificado)

        for _nome, _valor in _validacao.items():
            print(f"{_nome}: {_valor}")

        print(
            "\nCertificado válido:",
            all(_v == z3.unsat for _v in _validacao.values())
        )


    for _n, _m, _passo, _mensagem in resultado_itp["registo"]:

        print(
            f"n={_n}, m={_m} | "
            f"Passo {_passo}: {_mensagem}"
        )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Análise dos resultados

    #### **PDR**

    O PDR devolveu `safe` após a construção de quatro frames.

    O invariante obtido pode ser representado pela seguinte fórmula:

    $$
    Inv=(t_0\lor t_1)
    \land(c_1\rightarrow t_1)
    \land\neg(t_0\land t_1)
    \land(c_0\rightarrow\neg t_1)
    $$

    Esta fórmula garante que existe exatamente um testemunho e que um processo apenas pode estar na secção crítica se possuir o testemunho.

    As três condições da verificação independente devolveram `unsat`, confirmando que o invariante é válido e que o sistema é seguro para $N=2$.

    Verifica-se ainda que o invariante obtido não necessita das variáveis que representam os processos à espera.

    #### **Interpolantes e invariantes**

    O algoritmo devolveu `safe` após três iterações.

    Nas primeiras duas iterações, foi obtido o interpolante:

    $$
    C = \neg c_0 \land \neg c_1
    $$

    Este interpolante não é indutivo, pois um processo
    pode entrar na secção crítica.

    Na terceira iteração, para $n=1$ e $m=1$, a função
    `majorante` conseguiu encontrar uma fórmula indutiva.

    Todas as condições da verificação independente do
    invariante e do certificado devolveram `unsat`,
    confirmando a validade da prova de segurança para $N=2$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Conclusão

    Ambos os algoritmos conseguiram demonstrar a segurança
    do sistema para $N=2$, tendo sido verificada
    independentemente a validade dos invariantes obtidos.

    Embora os invariantes encontrados sejam diferentes,
    ambos são suficientes para garantir a exclusão mútua.

    Desta forma, foi possível ultrapassar as limitações
    da k-indução observadas na alínea anterior através
    da descoberta automática de invariantes indutivos.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4 — Variante insegura e BMC

    Nesta alínea pretende-se verificar se os algoritmos da alínea anterior conseguem detetar a insegurança do sistema após uma alteração da sua relação de transição.

    ### Variante insegura

    Foi acrescentada ao SFOTS a transição `regenerar`, que permite a um processo à espera e sem testemunho criar um novo testemunho.

    A condição necessária para executar esta transição é:

    $$
    w_i\land\neg t_i
    $$

    A transição atribui o valor verdadeiro a $t_i$, mantendo as restantes variáveis inalteradas.

    Para reutilizar a implementação do SFOTS, foi acrescentado o argumento booleano `variante` à relação de transição, permitindo ativar ou desativar esta ação.

    A regeneração do testemunho permite que existam vários testemunhos simultaneamente no sistema, comprometendo a exclusão mútua.

    ### Bounded Model Checking

    Para obter um contraexemplo concreto, foi implementado o algoritmo BMC no ficheiro `bmc.py`.

    Este algoritmo procura uma execução que comece no estado inicial e termine num estado de erro.

    Para cada valor de $k$, verifica-se a satisfabilidade da fórmula:

    $$
    I(s_0)\land
    \bigwedge_{i=0}^{k-1}T(s_i,s_{i+1})
    \land E(s_k)
    $$

    A procura é realizada para valores crescentes de $k$, desde zero até ao limite definido.

    Caso seja encontrado um resultado `sat`, é devolvido o menor traço de erro encontrado.

    Para apresentar esse traço, reutiliza-se a função `apresenta_traco` da alínea 2, ativando o argumento `variante`.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes

    #### Teste 1 — Verificação da variante insegura

    Considera-se um sistema com dois processos, permitindo a regeneração do testemunho.

    Executam-se o PDR e o algoritmo de interpolantes e invariantes, esperando-se que ambos detetem a insegurança do sistema.
    """)
    return


@app.cell
def _():
    pdr_inseguro = verifica_pdr(2, variante=True)

    itp_inseguro = verifica_interpolantes(2, variante=True)

    print("PDR:", pdr_inseguro["resultado"])
    print("Interpolantes:", itp_inseguro["resultado"])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    #### Teste 2 — Obtenção de um traço de erro

    Aplica-se o BMC ao sistema original e à sua variante insegura, considerando dois processos e um limite de dez transições.

    Pretende-se comparar os resultados e apresentar o traço de erro encontrado na variante insegura.
    """)
    return


@app.cell
def _():
    bmc_original = bmc(2, 10, variante=False)

    bmc_inseguro = bmc(2, 10, variante=True)

    print("Sistema original:", bmc_original["resultado"])
    print("Variante insegura:", bmc_inseguro["resultado"])

    if bmc_inseguro["resultado"] == z3.sat:

        print("\nNúmero de transições:", bmc_inseguro["k"])

        apresenta_traco(bmc_inseguro, variante=True)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Análise dos resultados

    No sistema original, o BMC não encontra nenhum estado de erro acessível até ao limite de dez transições.

    Na variante insegura, é encontrado um traço de erro com cinco transições.

    Ao longo desse traço, um processo regenera um testemunho enquanto o testemunho original ainda existe. Desta forma, dois processos passam a possuir autorização para entrar na secção crítica.

    O último estado viola a propriedade de segurança, uma vez que ambos os processos se encontram simultaneamente na secção crítica.

    Ao contrário do contraexemplo obtido no passo indutivo da alínea 2, este traço começa no estado inicial do SFOTS, demonstrando que o erro é efetivamente acessível.

    ### Conclusão

    A regeneração do testemunho torna o sistema inseguro, pois deixa de estar garantida a existência de um único testemunho.

    O traço obtido através do BMC demonstra a violação da exclusão mútua.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5 — Comparação do desempenho dos algoritmos

    Nesta alínea pretende-se comparar o desempenho do PDR, do algoritmo de interpolantes e invariantes e do Spacer, considerando um número crescente de processos.

    ### Spacer

    Para além dos algoritmos implementados na alínea 3, foi acrescentada a verificação direta da segurança através do Spacer, utilizando o solver `z3.SolverFor("HORN")`.

    Para tal, declara-se um predicado desconhecido $R$, que representa uma aproximação dos estados acessíveis do sistema.

    São definidas três CHCs:

    **Inicialização:**

    $$
    I(s)\Rightarrow R(s)
    $$

    **Preservação:**

    $$
    R(s)\land T(s,p)\Rightarrow R(p)
    $$

    **Segurança:**

    $$
    R(s)\land E(s)\Rightarrow\bot
    $$

    Caso o solver devolva `sat`, é possível extrair um invariante que demonstra a segurança do sistema.

    ### Métricas de comparação

    Para comparar os três algoritmos, foram consideradas as seguintes métricas:

    - **Tempo de execução:** medido em segundos através da função `time.perf_counter()`.
    - **Número de iterações:** indicador do progresso de cada algoritmo.
    - **Dimensão do invariante:** número de nós da árvore sintática da fórmula obtida, após simplificação.

    Uma vez que os algoritmos possuem diferentes mecanismos de funcionamento, foram utilizados os seguintes indicadores de iteração:

    | Algoritmo | Indicador |
    |---|---|
    | PDR | Número de frames criados. |
    | Interpolantes e invariantes | Número de iterações do ciclo principal. |
    | Spacer | Número de consultas internas do solver. |

    Estes indicadores permitem analisar a evolução de cada algoritmo, mas não representam necessariamente a mesma quantidade de trabalho computacional.

    A função `dimensao_invariante` calcula recursivamente o número de nós da fórmula:

    $$
    dim(F)=1+\sum_{f\in filhos(F)}dim(f)
    $$

    A função `comparacao` permite executar os três algoritmos e reunir os resultados numa estrutura comum.

    A implementação encontra-se no ficheiro `comparacao.py`.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes

    Inicialmente, pretendia-se realizar a comparação para
    $N \in \{2,3,4,5,6\}$.

    No entanto, devido às dificuldades encontradas na
    execução do algoritmo de interpolantes e invariantes,
    a comparação completa foi limitada a:

    $$
    N \in \{2,3\}
    $$
    """)
    return


@app.cell
def _():
    resultados_comparacao = comparacao([2, 3])

    _linhas = [
        "| N | Algoritmo | Resultado | Tempo (s) | Iterações | Dimensão |",
        "|---|---|---|---|---|---|"
    ]

    for _r in resultados_comparacao:

        _it = (
            _r["iteracoes"]
            if _r["iteracoes"] is not None
            else "N/D"
        )

        _dim = (
            _r["dimensao"]
            if _r["dimensao"] is not None
            else "N/D"
        )

        _linhas.append(
            f"| {_r['N']} | "
            f"{_r['algoritmo']} | "
            f"{_r['resultado']} | "
            f"{_r['tempo']:.6f} | "
            f"{_it} | {_dim} |"
        )

    mo.md("\n".join(_linhas))
    return (resultados_comparacao,)


@app.cell
def _(resultados_comparacao):
    for _r in resultados_comparacao:

        if _r["N"] == 2 and _r["algoritmo"] == "Spacer":

            print("Resultado:", _r["resultado"])

            if _r["resultado"] == "safe":

                print("\nInvariante:")
                print(_r["invariante"])

                print("\nVerificação independente:")

                _verificacao = verifica_invariante(
                    2, _r["invariante"]
                )

                for _nome, _valor in _verificacao.items():
                    print(f"{_nome}: {_valor}")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Análise dos resultados

    O aumento do número de processos implica um aumento do número de variáveis booleanas e, consequentemente, do espaço de estados do sistema.

    Como cada processo possui três variáveis booleanas, existem $2^{3N}$ combinações possíveis de valores, embora nem todas correspondam a estados acessíveis.

    Para $N=2$ e $N=3$, os três algoritmos conseguiram demonstrar a segurança do sistema.

    Relativamente ao tempo de execução, o Spacer foi o algoritmo mais rápido, seguido do PDR e do algoritmo de interpolantes e invariantes.

    Quanto à dimensão dos invariantes, o PDR obteve as fórmulas de menor dimensão, enquanto o algoritmo de interpolantes e invariantes obteve as de maior dimensão.

    Com o aumento de $N=2$ para $N=3$, observou-se um aumento do tempo de execução e da dimensão dos invariantes nos três algoritmos. Este aumento foi particularmente significativo no algoritmo de interpolantes e invariantes, cujo tempo de execução passou de aproximadamente 0,95 para 7,65 segundos.

    No entanto, a partir de $N=4$, o algoritmo de interpolantes e invariantes apresentou um tempo de execução demasiado elevado, impedindo a obtenção dos resultados.

    Foram realizadas várias tentativas de resolução, através da simplificação das fórmulas, da redução do número de iterações e da introdução de limites de tempo nas consultas ao solver. Contudo, não foi possível resolver o problema nem identificar a sua causa exata.

    Relativamente ao invariante obtido pelo Spacer para $N=2$, a verificação independente devolveu `unsat` nas três condições de inicialização, preservação e segurança, confirmando a sua validade.

    Importa ainda referir que o número de iterações não é diretamente comparável entre os três algoritmos, uma vez que representa métricas diferentes em cada implementação.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Conclusão

    Foi possível realizar a comparação dos três algoritmos para sistemas com dois e três processos.

    Contudo, devido às dificuldades encontradas na execução do algoritmo de interpolantes e invariantes para $N \geq 4$, não foi possível alargar a comparação a sistemas de maior dimensão.

    Assim, a comparação foi realizada parcialmente, não sendo possível retirar conclusões mais abrangentes sobre o desempenho dos três algoritmos.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## **Uso de ferramentas LLM**

    Durante a realização do Exercício 1 do Trabalho Prático 3, foi utilizada a ferramenta ChatGPT como apoio à compreensão do enunciado, ao desenvolvimento e revisão do código e à interpretação dos resultados.

    O apoio recebido incidiu nos seguintes aspetos:

    - **Alínea 1 — SFOTS:** esclarecimento do funcionamento das transições, nomeadamente das suas guardas, atualizações e condições de permanência. Revisão das funções desenvolvidas e apoio na construção da relação de transição e dos testes de validação do modelo.

    - **Alínea 2 — k-indução:** revisão da função adaptada do TP2, esclarecimento do passo indutivo e implementação da restrição de traços simples. Apoio na apresentação dos contraexemplos, na elaboração dos testes e na justificação da inacessibilidade dos estados encontrados.

    - **Alínea 3 — PDR e interpolantes:** esclarecimento dos conceitos de PDR, interpolantes, invariantes e CHCs. Apoio na adaptação das implementações disponibilizadas pelo docente ao SFOTS proposicional, na extração dos invariantes e na sua verificação independente.

    - **Alínea 4 — Variante insegura e BMC:** apoio na implementação da transição de regeneração do testemunho e na adaptação da relação de transição. Orientação e revisão da implementação do BMC, elaboração dos testes e adaptação da apresentação dos traços de erro.

    - **Alínea 5 — Comparação de desempenho:** esclarecimento da aplicação direta do Spacer através de CHCs, apoio na uniformização dos resultados dos três algoritmos, na recolha das métricas de desempenho e no cálculo da dimensão dos invariantes.

    A ferramenta foi também utilizada para esclarecer dúvidas sobre os resultados obtidos e elaboração dos testes.

     A conversa utilizada durante a realização do trabalho pode ser consultada no seguinte link:
    https://chatgpt.com/share/6b188437-901c-83eb-b937-91de53472d17
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Conclusão

    Neste exercício foram estudadas diferentes técnicas de verificação formal aplicadas a um sistema de exclusão mútua num anel com testemunho.

    A aplicação da k-indução permitiu compreender as limitações desta técnica, nomeadamente a consideração de estados inacessíveis no passo indutivo.

    A utilização do PDR e do algoritmo de interpolantes e invariantes permitiu demonstrar a segurança do sistema original para dois processos, tendo sido confirmada independentemente a validade dos invariantes obtidos.

    Ambos os algoritmos conseguiram também detetar a insegurança da variante do sistema, sendo esta confirmada pelo traço de erro obtido através do BMC.

    Por fim, foi possível comparar o desempenho dos três algoritmos para sistemas com dois e três processos. Contudo, não foi possível completar a comparação para sistemas de maior dimensão devido às dificuldades encontradas na execução do algoritmo de interpolantes e invariantes, cuja causa exata não foi identificada.
    """)
    return


if __name__ == "__main__":
    app.run()
