import Paper7.NativeDfsLagrangeLayout

/-! Complete register formulas for a coefficient page. All branches
depend only on the public point, page and coefficient numbers. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeDfsRing WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial Finset
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

def Means (e w ell:ℕ) (v:Fin h→ℕ) (m:ℕ→R) (lim:ℕ) (p:Expr h) (x:R):Prop:=
  p.Safe v lim ∧ p.value e w ell v m=x

theorem Means.read {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {a:Term h} {x:R}
    (safe:a.eval v<lim) (eq:m (a.eval v)=x):Means e w ell v m lim (.load a) x:=⟨safe,eq⟩
theorem Means.added {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {x y:R}
    (a:Means e w ell v m lim p x) (b:Means e w ell v m lim q y):Means e w ell v m lim (.binary 0 p q) (x+y):=
  ⟨⟨a.1,b.1⟩,congrArg₂ (·+·) a.2 b.2⟩
theorem Means.subbed {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {x y:R}
    (a:Means e w ell v m lim p x) (b:Means e w ell v m lim q y):Means e w ell v m lim (.binary 1 p q) (x-y):=
  ⟨⟨a.1,b.1⟩,congrArg₂ (·-·) a.2 b.2⟩
theorem Means.multiplied {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {x y:R}
    (a:Means e w ell v m lim p x) (b:Means e w ell v m lim q y):Means e w ell v m lim (.binary 2 p q) (x*y):=
  ⟨⟨a.1,b.1⟩,congrArg₂ (·*·) a.2 b.2⟩
theorem Means.inverted {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {x y:R}
    (a:Means e w ell v m lim p x) (b:Means e w ell v m lim q y):Means e w ell v m lim (.binary 3 p q) (inverseWord e w ell x):=
  ⟨⟨a.1,b.1⟩,congrArg (inverseWord e w ell) a.2⟩
theorem Means.yes {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {a b:Term h} {x:R}
    (eq:a.eval v=b.eval v) (hp:Means e w ell v m lim p x):Means e w ell v m lim (.branch a b p q) x:=by
  simpa only [Means,Expr.Safe,Expr.value,if_pos eq] using hp
theorem Means.no {e w ell lim:ℕ} {v:Fin h→ℕ} {m:ℕ→R} {p q:Expr h} {a b:Term h} {x:R}
    (eq:a.eval v≠b.eval v) (hq:Means e w ell v m lim q x):Means e w ell v m lim (.branch a b p q) x:=by
  simpa only [Means,Expr.Safe,Expr.value,if_neg eq] using hq

def srcX (i:Term h):Term h:=(Term.constant 2).plus i
def srcY (N i:Term h):Term h:=((Term.constant 2).plus N).plus i
def prev (k:Term h):Term h:=k.minus (.constant 1)
def zcell:Expr h:=.load (.constant 0)
def ocell:Expr h:=.load (.constant 1)
def firstCell (c:Term h):Expr h:=.branch c (.constant 0) ocell (.branch c (.constant 1) ocell zcell)
def innerCell (N d i k c:Term h):Expr h:=
  let q:=prev k
  let old:=fun j=>Expr.load (atT N d i q j)
  let xq:=Expr.load (srcX q)
  .branch q i (old c) (.branch c (.constant 0)
    (.binary 2 (old (.constant 0)) (.binary 1 (.load (srcX i)) xq))
    (.binary 1 (.branch c (.constant 1) zcell (old (prev c))) (.binary 2 (old c) xq)))
def endCell (N d i c:Term h):Expr h:=
  let e_:=offset N 1
  let yn:=Expr.load (srcY N i)
  let den:=Expr.load (atT N d i N (.constant 0))
  let wi:=Expr.load (atT N d i e_ (.constant 0))
  let old:=Expr.load (atT N d (prev i) e_ c)
  .branch c (.constant 0) (.binary 2 yn (.binary 3 den zcell))
    (.binary 0 (.branch i (.constant 0) zcell old) (.binary 2 wi (.load (atT N d i N c))))
def formula (N d i k c:Term h):Expr h:=.branch k (.constant 0) (firstCell c)
  (.branch k (offset N 1) (endCell N d i c) (innerCell N d i k c))

theorem base_le (N d i k c:ℕ):base N≤addr N d i k c:=by unfold addr;omega
theorem strict0 (N d i k c:ℕ):1<addr N d i k c:=by have a:=base_le N d i k c;unfold base at a;omega
theorem zero_read (e w ell N d i k c:ℕ) (v:Fin h→ℕ) (x y:ℕ→R):
    Means e w ell v (model e w ell N d x y) (addr N d i k c) zcell 0:=
  Means.read (Nat.zero_lt_of_lt (strict0 ..)) (zero_model ..)
theorem one_read (e w ell N d i k c:ℕ) (v:Fin h→ℕ) (x y:ℕ→R):
    Means e w ell v (model e w ell N d x y) (addr N d i k c) ocell 1:=
  Means.read (strict0 ..) (one_model ..)
theorem page_read {e w ell N d i k c j s t:ℕ} (v:Fin h→ℕ) (x y:ℕ→R) {a:Term h}
    (loc:a.eval v=addr N d j s t) (hs:s<N+2) (ht:t<d+1) (lt:addr N d j s t<addr N d i k c):
    Means e w ell v (model e w ell N d x y) (addr N d i k c) (.load a) (entry e w ell N x y j s t):=by
  apply Means.read (loc ▸ lt)
  rw [loc,cell _ _ _ _ _ _ _ _ _ _ hs ht]

theorem first_value (e w ell N d i:ℕ) (c:Term h) (v:Fin h→ℕ) (x y:ℕ→R):
    Means e w ell v (model e w ell N d x y) (addr N d i 0 (c.eval v)) (firstCell c) (entry e w ell N x y i 0 (c.eval v)):=by
  obtain ⟨coef,den⟩:=start x i (c.eval v-1)
  have hn:0≠N+1:=by omega
  unfold firstCell;rw [entry,if_neg hn]
  by_cases z:c.eval v=0
  · rw [if_pos z,den];exact Means.yes z (one_read ..)
  · rw [if_neg z,coef];apply Means.no z
    by_cases o:c.eval v=1
    · rw [if_pos (by omega:c.eval v-1=0)];exact Means.yes o (one_read ..)
    · rw [if_neg (by omega:c.eval v-1≠0)];exact Means.no o (zero_read ..)
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.first_value
