import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Raiz quadrada inteira

    ```
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    Variáveis: inteiros **sem sinal** de $w$ bits ($w$ par).
    Estado de erro: **overflow em $s+t$**.

    **Intuição do algoritmo.** O programa mantém sempre
    $$t = 2r+1 \qquad s = (r+1)^2$$
    porque $(r+2)^2 = (r+1)^2 + (2r+3)$: somar ao quadrado seguinte o ímpar seguinte dá o quadrado a seguir.
    O ciclo avança $r$ enquanto $(r+1)^2 \le n$, por isso termina com $r = \lfloor\sqrt n\rfloor$.
    """)
    return


@app.cell
def _():
    import time
    from z3 import (Ints, IntSort, BitVecs, BitVecSort, BoolSort, Function, ForAll, Implies, And, Not, SolverFor, ZeroExt, BVAddNoOverflow, ULE, ULT,Solver, sat, unsat)

    return (
        And,
        BVAddNoOverflow,
        BitVecSort,
        BitVecs,
        BoolSort,
        ForAll,
        Function,
        Implies,
        IntSort,
        Ints,
        Not,
        Solver,
        SolverFor,
        ULE,
        ULT,
        ZeroExt,
        sat,
        time,
        unsat,
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 1. CFA

    Seguindo o modelo de CFA das aulas, cada **local** tem uma relação de transição própria $\mathsf{T}_\ell$ (o bloco de
    código que executa) e cada **ramo** $\ell \to \ell'$ tem uma guarda $\mathsf{sw}_{\ell,\ell'}$ que só lê as variáveis.

    ### Locais

    | Local | Significado | Transição $\mathsf{T}_\ell$ |
    |---|---|---|
    | `inicio` | início do programa, depois de `INPUT n` | $r, s, t := 0, 1, 1$ |
    | `loop` | cabeça do `while`, avalia `s <= n` | identidade |
    | `corpo` | corpo do ciclo | $r, t, s := r+1,\; t+2,\; s+t+2$ |
    | `stop` | saída normal, onde se verifica o `assert` | identidade |
    | `error` | overflow em `s + t` | identidade |

    No corpo, `s = s + t` usa o $t$ já atualizado, por isso o novo $s$ é $s + (t+2)$.

    ### Ramos e guardas

    ```
    inicio ──[ 0 ≤ n < B             ]──► loop
    loop   ──[ s ≤ n ∧ s+t+2 < 2^w   ]──► corpo
    loop   ──[ s ≤ n ∧ s+t+2 ≥ 2^w   ]──► error
    loop   ──[ s > n                 ]──► stop
    corpo  ──[ True                  ]──► loop
    ```

    O overflow é testado **antes** de executar o corpo, no ramo `loop → error`, como na versão final do exemplo da
    multiplicação das aulas: se a soma $s + (t+2)$ não cabe em $w$ bits, o controlo passa para `error` em vez de `corpo`.
    Assim, o corpo só executa quando a soma cabe. Em `BitVec`, "$s+t+2 \ge 2^w$" escreve-se
    `Not(BVAddNoOverflow(s, t+2, False))`: a soma sem sinal não cabe em $w$ bits.

    Usando o invariante provado na alínea 3, em `loop` temos $t = 2r+1$ e $s = (r+1)^2 < 2^w$ (o próprio $s$ está
    guardado em $w$ bits). Como $t + 2 = 2r+3 \le (r+1)^2$ para $r \ge 2$, e $t + 2 \le 5$ para $r \in \{0,1\}$,
    o $t+2$ nunca faz overflow. O mesmo vale para $r+1$, porque $r < t$. Por isso, o único erro possível é o de $s+(t+2)$.
    """)
    return


@app.cell
def _(mo):
    # feito pelo claude, a partir do meu desenho do grafo
    mo.mermaid(
        """
    flowchart LR
        inicio(["inicio<br/>r,s,t := 0,1,1"]) -->|"0 ≤ n #lt; B"| loop(("loop"))
        loop -->|"s ≤ n ∧ s+t+2 #lt; 2^w"| corpo(["corpo<br/>r,t,s := r+1, t+2, s+t+2"])
        corpo -->|"True"| loop
        loop -->|"s ≤ n ∧ s+t+2 ≥ 2^w"| error((("error")))
        loop -->|"s > n"| stop((("stop<br/>r² ≤ n #lt; (r+1)²")))
        style error stroke:#c00,stroke-width:2px
        style stop stroke:#080,stroke-width:2px
    """
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Transformador *weakest pre-condition* de cada local

    Cada local é uma atribuição (ou a identidade), por isso o seu $\mathsf{wp}$ é uma substituição:

    $$
    \begin{aligned}
    \mathsf{wp}_{\text{inicio}}(Q) &= Q[r,s,t \leftarrow 0,1,1]\\
    \mathsf{wp}_{\text{loop}}(Q) &= Q\\
    \mathsf{wp}_{\text{corpo}}(Q) &= Q[r,t,s \leftarrow r+1,\, t+2,\, s+t+2]\\
    \mathsf{wp}_{\text{stop}}(Q) &= \mathsf{wp}_{\text{error}}(Q) = Q
    \end{aligned}
    $$

    Seja $Q_\ell$ o predicado associado ao fluxo do local $\ell$. Na representação orientada às pré-condições mais fracas,
    $Q_\ell$ é a conjunção, sobre os ramos que saem de $\ell$, de *guarda $\to \mathsf{wp}$ do destino aplicado ao seu predicado*
    (com $\mathit{ovf} \equiv s+t+2 \ge 2^w$):

    $$
    \begin{aligned}
    Q_{\text{inicio}} &= (0 \le n < B \to \mathsf{wp}_{\text{loop}}(Q_{\text{loop}}))\\
    Q_{\text{loop}} &= (s \le n \land \neg\mathit{ovf} \to \mathsf{wp}_{\text{corpo}}(Q_{\text{corpo}}))
      \;\land\; (s \le n \land \mathit{ovf} \to Q_{\text{error}})
      \;\land\; (s > n \to Q_{\text{stop}})\\
    Q_{\text{corpo}} &= \mathsf{wp}_{\text{loop}}(Q_{\text{loop}})\\
    Q_{\text{stop}} &= r^2 \le n < (r+1)^2 \qquad\text{(a pós-condição, o assert)}\\
    Q_{\text{error}} &= \mathsf{False}
    \end{aligned}
    $$

    O programa é parcialmente correto e seguro se $\mathsf{wp}_{\text{inicio}}(Q_{\text{inicio}})$ for válido, tomando para
    $Q_{\text{loop}}, Q_{\text{corpo}}$ a maior solução deste sistema de equações. Como há um ciclo, as equações são recursivas
    ($Q_{\text{loop}}$ depende de $Q_{\text{corpo}}$, que depende de $Q_{\text{loop}}$), e resolvê-las é encontrar um invariante,
    que é o que pedimos ao Spacer na alínea 2. A terminação é tratada na alínea 4.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 2. Sistemas de CHCs

    Cada ramo do CFA dá uma cláusula de Horn. Nos dois sistemas, **`sat`** quer dizer que o Spacer encontrou um modelo
    (uma anotação indutiva dos locais), e portanto o programa é **parcialmente correto e seguro**; **`unsat`** quer dizer
    que há uma execução que chega a `error` ou a `stop` com o `assert` falso. Escreve-se
    $\mathit{ovf} \equiv s+t+2 \ge 2^w$ e $\varphi \equiv r^2 \le n < (r+1)^2$.

    ### Sistema orientado às pré-condições

    Incógnitas $P_\ell(n,r,s,t)$: a **pré-condição** de cada local (os estados com que se pode entrar em $\ell$).
    Para cada ramo $(a,b)$: $\;\mathsf{T}_a(X,X') \land \mathsf{sw}_{a,b}(X') \land P_a(X) \to P_b(X')$.

    1. $\mathsf{True} \to P_{\text{inicio}}(n,r,s,t)$
    2. `inicio → loop`: $\;P_{\text{inicio}}(n,r,s,t) \land 0 \le n < B \to P_{\text{loop}}(n,0,1,1)$
    3. `loop → corpo`: $\;P_{\text{loop}}(n,r,s,t) \land s \le n \land \neg\mathit{ovf} \to P_{\text{corpo}}(n,r,s,t)$
    4. `loop → error`: $\;P_{\text{loop}}(n,r,s,t) \land s \le n \land \mathit{ovf} \to P_{\text{error}}(n,r,s,t)$
    5. `loop → stop`: $\;P_{\text{loop}}(n,r,s,t) \land s > n \to P_{\text{stop}}(n,r,s,t)$
    6. `corpo → loop`: $\;P_{\text{corpo}}(n,r,s,t) \to P_{\text{loop}}(n,\,r+1,\,s+t+2,\,t+2)$
    7. $P_{\text{stop}}(n,r,s,t) \land \neg\varphi \to \mathsf{False}$
    8. $P_{\text{error}}(n,r,s,t) \to \mathsf{False}$

    ### Sistema orientado às pós-condições

    Incógnitas $Q_\ell(n,r,s,t)$: a **pós-condição** de cada local (os estados com que se pode sair de $\ell$).
    Para cada ramo $(a,b)$: $\;\mathsf{T}_b(X,X') \land \mathsf{sw}_{a,b}(X) \land Q_a(X) \to Q_b(X')$.

    1. $\mathsf{T}_{\text{inicio}} \to Q_{\text{inicio}}$: $\;Q_{\text{inicio}}(n,0,1,1)$ para todo o $n$
    2. `inicio → loop`: $\;0 \le n < B \land Q_{\text{inicio}}(n,r,s,t) \to Q_{\text{loop}}(n,r,s,t)$
    3. `loop → corpo`: $\;s \le n \land \neg\mathit{ovf} \land Q_{\text{loop}}(n,r,s,t) \to Q_{\text{corpo}}(n,\,r+1,\,s+t+2,\,t+2)$
    4. `loop → error`: $\;s \le n \land \mathit{ovf} \land Q_{\text{loop}}(n,r,s,t) \to Q_{\text{error}}(n,r,s,t)$
    5. `loop → stop`: $\;s > n \land Q_{\text{loop}}(n,r,s,t) \to Q_{\text{stop}}(n,r,s,t)$
    6. `corpo → loop`: $\;Q_{\text{corpo}}(n,r,s,t) \to Q_{\text{loop}}(n,r,s,t)$
    7. $Q_{\text{stop}}(n,r,s,t) \land \neg\varphi \to \mathsf{False}$
    8. $Q_{\text{error}}(n,r,s,t) \to \mathsf{False}$

    A diferença está em onde a transição do local entra: no primeiro sistema, a transição da **origem** é aplicada antes
    da guarda; no segundo, a guarda é avaliada à saída da origem e aplica-se a transição do **destino**.

    ### Extra: sistema dual (para trás)

    Como na parte 3 do capítulo, pode também usar-se o sistema dual $\Sigma^\top$: as incógnitas $\mathit{Mau}_\ell$ são os estados
    **a partir dos quais se chega a um erro**, e anda-se para trás nos ramos. O complemento $\neg\mathit{Mau}_\ell$ é um modelo
    do sistema anterior.

    1. $s \le n \land \mathit{ovf} \to \mathit{MauLoop}(n,r,s,t)$
    2. $s \le n \land \neg\mathit{ovf} \land \mathit{MauCorpo}(n,r,s,t) \to \mathit{MauLoop}(n,r,s,t)$
    3. $\mathit{MauLoop}(n,\,r+1,\,s+t+2,\,t+2) \to \mathit{MauCorpo}(n,r,s,t)$
    4. $s > n \land \neg\varphi \to \mathit{MauLoop}(n,r,s,t)$
    5. $0 \le n < B \land \mathit{MauLoop}(n,0,1,1) \to \mathsf{False}$

    ### Codificação em `Int` e em `BitVec`

    Em `Int` os inteiros são matemáticos, e o overflow é codificado explicitamente como $s+t+2 \ge 2^w$. Em `BitVec` a aritmética
    é a da máquina (módulo $2^w$), as comparações têm de ser **sem sinal** (`ULE`, `ULT`; o `<` do Z3 em `BitVec` é com sinal), e
    o overflow deteta-se com `BVAddNoOverflow`. Na pós-condição em `BitVec`, $r$ e $n$ são estendidos para $2w+1$ bits (`ZeroExt`)
    antes de multiplicar, para que $(r+1)^2$ não dê a volta.

    A função `ambiente` devolve as variáveis e as fórmulas comuns na codificação escolhida; cada sistema é uma função de $w$, $B$,
    do domínio e de se inclui ou não a pós-condição.
    """)
    return


@app.cell
def _(
    And,
    BVAddNoOverflow,
    BitVecSort,
    BitVecs,
    IntSort,
    Ints,
    Not,
    ULE,
    ULT,
    ZeroExt,
):
    LOCAIS = ['inicio', 'loop', 'corpo', 'stop', 'error']

    def ambiente(w, bv):
        """Variáveis n, r, s, t e as fórmulas comuns, em BitVec (bv=True) ou Int."""
        if bv:
            n, r, s, t = BitVecs('n r s t', w)
            S = BitVecSort(w)
            le = ULE
            ovf = Not(BVAddNoOverflow(s, t + 2, False)) # s + (t+2) não cabe em w bits
            R, N = ZeroExt(w + 1, r), ZeroExt(w + 1, n)
            post = And(ULE(R*R, N), ULT(N, (R+1)*(R+1))) # r² <= n < (r+1)², sem dar a volta
            pre = lambda B: ULT(n, B) # 0 <= n é sempre verdade sem sinal
        else:
            n, r, s, t = Ints('n r s t')
            S = IntSort()
            le = lambda a, b: a <= b
            ovf = s + t + 2 >= 2**w
            post = And(r*r <= n, n < (r+1)*(r+1))
            pre = lambda B: And(0 <= n, n < B)
        return n, r, s, t, S, le, ovf, post, pre

    return LOCAIS, ambiente


@app.cell
def _(
    And,
    BoolSort,
    ForAll,
    Function,
    Implies,
    LOCAIS,
    Not,
    SolverFor,
    ambiente,
):
    # fórmulas feitas por mim, mas o claude ajudou a formar as funções
    def sistema_pre(w, B, bv=False, com_post=True):
        """Sistema orientado às pré-condições: incógnitas P_l à entrada de cada local."""
        n, r, s, t, S, le, ovf, post, pre = ambiente(w, bv)
        X = [n, r, s, t]
        P = {l: Function('P_' + l, S, S, S, S, BoolSort()) for l in LOCAIS}
        sol = SolverFor('HORN')
        sol.add(ForAll(X, P['inicio'](*X))) # 1: True -> P_inicio
        sol.add(ForAll(X, Implies(And(P['inicio'](*X), pre(B)), P['loop'](n, 0, 1, 1)))) # 2: inicio -> loop
        sol.add(ForAll(X, Implies(And(P['loop'](*X), le(s, n), Not(ovf)), P['corpo'](*X)))) # 3: loop -> corpo
        sol.add(ForAll(X, Implies(And(P['loop'](*X), le(s, n), ovf), P['error'](*X)))) # 4: loop -> error
        sol.add(ForAll(X, Implies(And(P['loop'](*X), Not(le(s, n))), P['stop'](*X)))) # 5: loop -> stop
        sol.add(ForAll(X, Implies(P['corpo'](*X), P['loop'](n, r + 1, s + t + 2, t + 2)))) # 6: corpo -> loop
        if com_post:
            sol.add(ForAll(X, Implies(And(P['stop'](*X), Not(post)), False))) # 7: stop satisfaz o assert
        sol.add(ForAll(X, Implies(P['error'](*X), False))) # 8: error inalcançável
        return sol, P

    return (sistema_pre,)


@app.cell
def _(
    And,
    BoolSort,
    ForAll,
    Function,
    Implies,
    LOCAIS,
    Not,
    SolverFor,
    ambiente,
):
    def sistema_pos(w, B, bv=False, com_post=True):
        """Sistema orientado às pós-condições: incógnitas Q_l à saída de cada local."""
        n, r, s, t, S, le, ovf, post, pre = ambiente(w, bv)
        X = [n, r, s, t]
        Q = {l: Function('Q_' + l, S, S, S, S, BoolSort()) for l in LOCAIS}
        sol = SolverFor('HORN')
        sol.add(ForAll([n], Q['inicio'](n, 0, 1, 1))) # 1: T_inicio -> Q_inicio
        sol.add(ForAll(X, Implies(And(pre(B), Q['inicio'](*X)), Q['loop'](*X)))) # 2: inicio -> loop
        sol.add(ForAll(X, Implies(And(le(s, n), Not(ovf), Q['loop'](*X)),
                                  Q['corpo'](n, r + 1, s + t + 2, t + 2)))) # 3: loop -> corpo
        sol.add(ForAll(X, Implies(And(le(s, n), ovf, Q['loop'](*X)), Q['error'](*X)))) # 4: loop -> error
        sol.add(ForAll(X, Implies(And(Not(le(s, n)), Q['loop'](*X)), Q['stop'](*X)))) # 5: loop -> stop
        sol.add(ForAll(X, Implies(Q['corpo'](*X), Q['loop'](*X)))) # 6: corpo -> loop
        if com_post:
            sol.add(ForAll(X, Implies(And(Q['stop'](*X), Not(post)), False))) # 7: stop satisfaz o assert
        sol.add(ForAll(X, Implies(Q['error'](*X), False))) # 8: error inalcançável
        return sol, Q

    return (sistema_pos,)


@app.cell
def _(And, BoolSort, ForAll, Function, Implies, Not, SolverFor, ambiente):
    def sistema_dual(w, B, bv=False, com_post=True):
        """Sistema dual (para trás): Mau_l são os estados a partir dos quais se chega a um erro."""
        n, r, s, t, S, le, ovf, post, pre = ambiente(w, bv)
        X = [n, r, s, t]
        MauLoop  = Function('MauLoop',  S, S, S, S, BoolSort())
        MauCorpo = Function('MauCorpo', S, S, S, S, BoolSort())
        sol = SolverFor('HORN')
        sol.add(ForAll(X, Implies(And(le(s, n), ovf), MauLoop(*X))))  # 1: loop -> error
        sol.add(ForAll(X, Implies(And(le(s, n), Not(ovf), MauCorpo(*X)), MauLoop(*X)))) # 2: loop -> corpo
        sol.add(ForAll(X, Implies(MauLoop(n, r + 1, s + t + 2, t + 2), MauCorpo(*X)))) # 3: corpo -> loop
        if com_post:
            sol.add(ForAll(X, Implies(And(Not(le(s, n)), Not(post)), MauLoop(*X)))) # 4: loop -> stop, assert falso
        sol.add(ForAll([n], Implies(And(pre(B), MauLoop(n, 0, 1, 1)), False))) # 5: o início não é mau
        return sol, [MauLoop, MauCorpo]

    return (sistema_dual,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Testes

    Cada sistema é corrido em `Int` com $w = 4$ (com e sem a pós-condição, e com $B$ e $B+1$) e em BitVec com $w = 4$ (para $B$ e $B+1$) e com $w = 6$ (para $B$).. Cada caso tem um limite de 30 s: `unknown` quer dizer que o Spacer não respondeu nesse tempo. A célula seguinte demora alguns minutos.
    """)
    return


@app.cell
def _(sistema_dual, sistema_pos, sistema_pre, time):
    def corre(sistema, dominio, w, B, com_post, timeout_ms=30000):
        sol, _ = sistema(w, B, dominio == 'BitVec', com_post)
        sol.set('timeout', timeout_ms)
        t0 = time.time()
        res = sol.check()
        return str(res), time.time() - t0

    CASOS = [
        ('Int',    4,  9, True),
        ('Int',    4,  9, False),
        ('Int',    4, 10, False),
        ('BitVec', 4,  9, True),
        ('BitVec', 4, 10, True),
        ('BitVec', 6, 49, True),
    ]

    resultados = []
    for _nome, _sistema in [('pré', sistema_pre), ('pós', sistema_pos), ('dual', sistema_dual)]:
        for _dominio, _w, _B, _cp in CASOS:
            _res, _dt = corre(_sistema, _dominio, _w, _B, _cp)
            resultados.append((_nome, _dominio, _w, _B, _cp, _res, _dt))
            print(f"{_nome:5} {_dominio:6} w={_w} B={_B:<3} assert={_cp!s:5} -> {_res:8} ({_dt:.2f} s)")
    return (resultados,)


@app.cell
def _(mo, resultados):
    _linhas = ["| sistema | domínio | w | B | assert | resultado | tempo |", "|---|---|---|---|---|---|---|"]
    for _nome, _dominio, _w, _B, _cp, _res, _dt in resultados:
        _linhas.append(f"| {_nome} | {_dominio} | {_w} | {_B} | {'sim' if _cp else 'não'} | {_res} | {_dt:.2f} s |")
    mo.md("### Resultados\n\n" + "\n".join(_linhas))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Limites encontrados

    Num teste à parte, com uma codificação anterior equivalente (overflow testado depois do incremento), o sistema
    orientado às pré-condições em `BitVec` com $w = 8$, $B = 225$ não respondeu em 41 minutos, e em `Int` com a
    pós-condição não respondeu em 16 minutos.

    **Conclusões**

    * Em `Int`, os sistemas orientados às pré- e às pós-condições só resolvem sem a pós-condição (`sat` com $B = 9$ e
      `unsat` com $B = 10$, em menos de 0,2 s). Com ela, aparece $r^2$ (aritmética não linear, que não é decidível) e o
      Spacer não responde em 30 s: para provar o `assert`, teria de descobrir um invariante não linear, como $s = (r+1)^2$.
    * O sistema dual resolve em `Int` mesmo com a pós-condição (0,2 s): partindo dos estados maus, não precisa de
      inventar esse invariante.
    * Em `BitVec`, a não linearidade deixa de ser problema, porque o solver trabalha bit a bit, mas o custo cresce
      muito com $w$: os sistemas pré e pós resolvem $w = 4$ em 0,5 s, mas com $w = 6$ esgotam o limite de 30 s
      (num teste anterior com 120 s, resolveram em cerca de 43 s), e com $w = 8$ não responderam em 41 minutos.
    * O sistema dual em `BitVec` teve um comportamento irregular: esgotou o limite com $w = 4$, mas resolveu $w = 6$
      em 1,4 s. O desempenho do Spacer depende das suas heurísticas e não cresce de forma regular com o tamanho do
      problema. Nesses casos, o Spacer demorou 70 a 80 s a parar, apesar do limite de 30 s.
    * Em todos os casos que terminaram, os resultados confirmam a alínea 3: `sat` com $B = (2^{w/2}-1)^2$ e
      `unsat` com $B + 1$.
    * Com o invariante dado, o Z3 prova as três condições da alínea 3 em `Int` (célula `verifica_invariante`), apesar de
      serem não lineares: o que o Spacer não conseguia era descobrir esse invariante sozinho.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. O maior $B$

    O invariante do programa no `loop` é $I \equiv t = 2r+1 \;\wedge\; s = (r+1)^2 \;\wedge\; r^2 \le n.$
    * **Início:** com $r, s, t = 0, 1, 1$ tem-se $1 = 2\cdot 0+1$, $1 = (0+1)^2$ e $0 \le n$.
    * **Preservação:** se vale $I$ e $s \le n$, depois de $r, t, s := r+1,\, t+2,\, s+t+2$ tem-se
      $t' = 2r+3 = 2r'+1$ e $s' = (r+1)^2 + (2r+3) = (r+2)^2 = (r'+1)^2$; o novo $r'^2 \le n$ vem da guarda,
      porque $r'^2 = (r+1)^2 = s \le n$.
    * **Saída:** se vale $I$ e $s > n$, então $r^2 \le n < (r+1)^2$, que é o `assert`.
    Vale no início ($r, s, t = 0, 1, 1$) e mantém-se em cada volta do ciclo: se vale e se executa o corpo,
    os novos valores são $r' = r+1$, $t' = 2r+3 = 2r'+1$ e $s' = (r+1)^2 + (2r+3) = (r+2)^2 = (r'+1)^2$.
    """)
    return


@app.cell
def _(And, Implies, Ints, Not, Solver, sat, unsat):
    # feito pelo claude 

    def verifica_invariante():
        n, r, s, t = Ints('n r s t')

        def I(r, s, t):
            return And(t == 2*r + 1, s == (r + 1)*(r + 1), r*r <= n)

        condicoes = {
            'início':      Implies(0 <= n, I(0, 1, 1)),
            'preservação': Implies(And(I(r, s, t), s <= n), I(r + 1, s + t + 2, t + 2)),
            'saída':       Implies(And(I(r, s, t), s > n), And(r*r <= n, n < (r + 1)*(r + 1))),
        }

        resultados = {}
        for nome, cond in condicoes.items():
            sol = Solver()
            sol.add(Not(cond))                      # procura um contraexemplo
            res = sol.check()
            resultados[nome] = 'válida' if res == unsat else f'{res}: {sol.model() if res == sat else ""}'
        return resultados

    verifica_invariante()
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    A soma que pode dar overflow é, com os valores do `loop`,
    $$s + (t+2) = (r+1)^2 + (2r+3) = r^2 + 4r + 4 = (r+2)^2.$$

    Para $w = 4$, o overflow acontece quando $(r+2)^2 = 16$, ou seja, $r = 2$. Para tentar entrar no corpo
    com $r = 2$ é preciso $s = 9 \le n$. Por isso, qualquer $n \le 8$ é seguro, e $n = 9$ já dá overflow.
    Como o `assume` é $n < B$, o maior $B$ seguro é $B = 9$.

    Generalizando, com $M = 2^{w/2}$ (inteiro, porque $w$ é par), de modo que $2^w = M^2$:
    a soma $(r+2)^2$ chega a $M^2$ quando $r = M - 2$. Para chegar a essa soma com esse $r$, é preciso
    $s = (M-1)^2 \le n$, ou seja, o primeiro $n$ mau é $n = (M-1)^2$. Então:
    $$B = (M-1)^2 = (2^{w/2} - 1)^2$$

    O invariante $I$ foi provado com inteiros matemáticos, e o programa usa aritmética módulo $2^w$. A ligação faz-se
    por indução no número de voltas: enquanto nenhuma soma der overflow (o $t+2$ pela alínea 1 e o $s+t+2$ pelo
    argumento seguinte), os valores em $w$ bits coincidem com os inteiros, e portanto $I$ vale também no programa.

    **Seguro para $B$.** Se $n < (M-1)^2$, a guarda $s \le n$ só deixa passar estados com $(r+1)^2 = s \le n < (M-1)^2$,
    ou seja, $r + 2 \le M - 1$. Então $s + t + 2 = (r+2)^2 \le (M-1)^2 < M^2 = 2^w$, e nunca há overflow.

    **Inseguro para $B + 1$.** Com $B + 1$ passa a ser permitido $n = (M-1)^2$. O ciclo chega mesmo a $r = M - 2$:
    para cada $r < M - 2$, a guarda deixa passar, porque $s = (r+1)^2 \le (M-2)^2 \le (M-1)^2 = n$, e a soma não dá
    overflow, porque $(r+2)^2 \le (M-1)^2 < 2^w$ (o mesmo argumento do caso seguro). Com $r = M - 2$ tem-se
    $s = (M-1)^2 \le n$, e a soma $s + t + 2 = M^2 = 2^w$ não cabe em $w$ bits: o controlo passa para `error`.
    O caso $w = 2$ também está coberto: $M = 2$, $B = 1$ e, com $n = 1$, logo no estado inicial ($r = 0 = M-2$)
    tem-se $s = 1 \le 1$ e $s + t + 2 = 4 = 2^2$.

    **É o maior.** Qualquer $B' > B$ também permite $n = (M-1)^2$, e esse $n$ leva a `error`, como acabámos de ver.
    Por isso, todos os valores maiores do que $B$ são inseguros, e $B = (2^{w/2}-1)^2$ é o maior $B$ seguro.

    Exemplo com $w = 4$ e $n = 9$:

    | r | s | t | $s \le n$? |
    |---|---|---|---|
    | 0 | 1 | 1 | sim |
    | 1 | 4 | 3 | sim |
    | 2 | 9 | 5 | sim, mas $s + t + 2 = 16 = 2^4$: overflow, vai para `error` |

    O Spacer confirma estes valores (ver a tabela de resultados da alínea 2).
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Terminação

    Usamos a ranking function $V = n - s$.

    * **Nunca é negativa enquanto o ciclo corre:** o ciclo só corre se $s \le n$, ou seja, $V = n - s \ge 0$.
    * **Desce em cada volta:** no corpo, o $s$ passa a $s + t + 2$ e o $n$ não muda. Como $t \ge 1$ (pelo invariante
      $I$, $t = 2r + 1$ com $r \ge 0$; ou porque $t$ começa em 1 e só aumenta, sem overflow em $t + 2$ pela alínea 1),
      tem-se $t + 2 \ge 3$, e portanto $V' = n - (s+t+2) \le V - 3 < V$.

    Como $V$ é um natural dentro do ciclo e desce pelo menos 3 em cada volta, o ciclo não pode correr para sempre.
    Se houver overflow, a execução para em `error`, que também é um local terminal.

    A prova usa que não há overflow, e isso é o que a alínea 3 garante para $n < B$. Sem essa garantia (por exemplo,
    se o `assume` permitisse $n = 2^w - 1$ e o overflow não fosse tratado como erro), em `BitVec` o $s$ daria a volta,
    a guarda $s \le n$ seria sempre verdadeira e o ciclo não terminaria.

    Em CHCs, juntámos ao sistema orientado às pré-condições (sem a pós-condição, em `Int`, $w = 4$, $B = 9$) duas regras:

    * A (nunca é negativa): $P_{\text{loop}}(n,r,s,t) \wedge s \le n \wedge n - s < 0 \to \mathsf{False}$
    * B (desce): $P_{\text{corpo}}(n,r,s,t) \wedge n-(s+t+2) \ge n-s \to \mathsf{False}$

    A regra A é válida pela própria guarda ($s \le n$ e $n - s < 0$ são contraditórios), por isso o conteúdo da prova
    está na regra B. Esta só falha se $t + 2 \le 0$: o Spacer tem de encontrar para $P_{\text{corpo}}$ um invariante
    que exclua $t \le -2$, por exemplo $t \ge 1$.

    **Resultado:** o Spacer respondeu `sat` em 121 ms. Como o sistema é satisfazível, $V = n - s$ é uma ranking function para este caso, e o invariante encontrado para $P_{\text{corpo}}$ inclui $t > 0$, que é o que garante que $V$ desce.
    """)
    return


@app.cell
def _(And, ForAll, Implies, Ints, sistema_pre):
    _w, _B = 4, 9
    solT, PT = sistema_pre(_w, _B, bv=False, com_post=False)
    _n, _r, _s, _t = Ints('n r s t')
    _X = [_n, _r, _s, _t]
    solT.set('timeout', 60000)

    # Regra A: V = n - s nunca é negativa quando o ciclo corre
    solT.add(ForAll(_X, Implies(And(PT['loop'](*_X), _s <= _n, _n - _s < 0), False)))

    # Regra B: V desce em cada execução do corpo
    solT.add(ForAll(_X, Implies(And(PT['corpo'](*_X), _n - (_s + _t + 2) >= _n - _s), False)))

    resT = solT.check()
    print(resT)
    if str(resT) == 'sat':
        print(solT.model())
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Uso de ferramentas LLM

    Neste exercício usei o Claude (Anthropic) como apoio ao estudo e à escrita:

    * **Estudo da matéria:** explicações de CFA, *weakest pre-condition*, CHCs, Spacer e ranking functions.
    * Organização dos "passos" que tinha de fazer
    * **CHCs (alínea 2):** escrevi as regras dos dois sistemas e o código `Int`; o Claude reviu e corrigiu erros
      de sintaxe e de lógica.
    * **Maior B (alínea 3):** a simulação à mão, o invariante e a dedução do B foram feitos por mim, guiada
      pelo Claude; a redação final da prova foi feita com a ajuda do Claude.
    * **Terminação (alínea 4):** a escolha da ranking function e as regras em CHCs foram feitas por mim, com
      a revisão do Claude; o texto foi proposto pelo Claude.
    * **Organização final** do notebook feita pelo Claude.
    * Numa primeira versão, os dois sistemas de CHCs seguiam outra interpretação (um sistema para a frente e outro para trás). Ao rever as notas do capítulo 4 (partes 2 e 3), verifiquei que o modelo das aulas coloca as transições nos locais e define os dois sistemas com as incógnitas $P_\ell$ e $Q_\ell$. O trabalho foi adaptado a esse modelo com a ajuda do Claude, e a versão anterior do sistema para trás foi mantida como sistema dual.

    Conversa: [https://claude.ai/share/02da7638-a8a8-437d-8fd3-5d36f9067f0c](https://claude.ai/share/02da7638-a8a8-437d-8fd3-5d36f9067f0c)
    """)
    return


if __name__ == "__main__":
    app.run()
