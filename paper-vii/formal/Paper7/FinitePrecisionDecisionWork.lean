import Paper7.FinitePrecisionDenseElimination

/-! Charges the concrete pivot scans, adjustments, coordinate products,
graph scalings, projections and final membership operations of the
materialized finite-promise decision algorithm. -/

namespace Paper7.BinaryElimination

def elimBound (D m:ℕ) := D*(3*(m+D)+1)
def roundBound (D:ℕ) := D*D+elimBound D (D+D*D)
def closeBound (D m:ℕ) := elimBound D (m+1)+D*roundBound D

variable {R:Type*} [CommRing R]

def closureWork (t:Flag R ⊤ ⊥) (inputs:List R) : ℕ→ℕ
  | 0=>(t.eliminate (1::inputs)).work
  | k+1=>
    let v:=closureRound t inputs k
    let ps:=products v
    closureWork t inputs k+ps.length+(t.eliminate (v++ps)).work

theorem closureWork_bound (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ) :
    closureWork t inputs k≤elimBound t.depth (inputs.length+1)+k*roundBound t.depth := by
  induction k with
  | zero=>simpa only [closureWork,Nat.zero_mul,Nat.add_zero,List.length_cons,elimBound] using t.work_bound (1::inputs)
  | succ k ih=>
    let v:=closureRound t inputs k
    have hv:v.length=t.depth:=round_length _ _ _
    have h:=t.work_bound (v++products v)
    rw [List.length_append,products_length,hv] at h
    change closureWork t inputs k+(products v).length+(t.eliminate (v++products v)).work≤_
    rw [products_length,hv]
    unfold roundBound elimBound at ih ⊢
    nlinarith

variable {G:Type*} [AddCommGroup G]

def scanWork : List (Row G)→G→ℕ
  | [],_=>0
  | r::rs,x=>if r.test x=0 then 1+scanWork rs x else
      if r.test r.pivot=0 then 2 else 3+scanWork rs (x-r.pivot)

theorem scanWork_bound (v:List (Row G)) (x:G) : scanWork v x≤3*v.length := by
  induction v generalizing x with
  | nil=>rfl
  | cons r rs ih=>
    have h1:=ih x
    have h2:=ih (x-r.pivot)
    simp only [scanWork,List.length_cons];split_ifs <;> omega

end Paper7.BinaryElimination

namespace Paper7.PromisePrecision.Dense

open FinitePrecision BinaryElimination

variable {n r w:ℕ}

theorem orders_length (raw:Fin r→Fin n→ℤ) (w:ℕ) (L:List ℕ) : (orders raw w L).length=n*w := by
  cases L <;> exact (round_length _ _ _).trans (full_depth n w)

theorem saturate_length (a:ℕ) (v:List (Dense n w)) :
    (saturate n w a v).length=n+v.length+n*w := by
  simp [saturate,Flag.rest_length,graphRows,unitRows,standard,firstFactor_depth]

def phaseBound (n D:ℕ) := n+(n+D)+elimBound D (n+D)+(n+2*D)+closeBound D (n+2*D)

def orderWork (raw:Fin r→Fin n→ℤ) (w:ℕ) : List ℕ→ℕ
  | []=>closureWork (full n w) ((wordsOfInput w raw).map (pack n w)) (n*w)
  | a::L=>
    let v:=orders raw w L
    let g:=graphRows (scaled n w a) (unitRows n w) v
    let q:=saturate n w a v
    orderWork raw w L + n+g.length+((firstFactor n w).eliminate g).work+q.length+
      closureWork (full n w) q (n*w)

theorem orderWork_bound (raw:Fin r→Fin n→ℤ) (w:ℕ) (L:List ℕ) :
    orderWork raw w L≤closeBound (n*w) r+L.length*phaseBound n (n*w) := by
  let D:=n*w
  induction L with
  | nil=>
    have h:=closureWork_bound (full n w) ((wordsOfInput w raw).map (pack n w)) (n*w)
    simpa only [orderWork,full_depth,List.length_map,wordsOfInput,List.length_ofFn,List.length_nil,
      Nat.zero_mul,Nat.add_zero,closeBound] using h
  | cons a L ih=>
    let v:=orders raw w L
    let g:=graphRows (scaled n w a) (unitRows n w) v
    let q:=saturate n w a v
    have hv:v.length=D:=orders_length _ _ _
    have hg:g.length=n+D:=by simp [g,graphRows,unitRows,standard,hv]
    have hq:q.length=n+2*D:=by
      change (saturate n w a v).length=_
      rw [saturate_length,hv];dsimp [D];omega
    have he:((firstFactor n w).eliminate g).work≤elimBound D (n+D) := by
      simpa only [firstFactor_depth,hg,D,elimBound] using (firstFactor n w).work_bound g
    have hc:closureWork (full n w) q (n*w)≤closeBound D (n+2*D) := by
      simpa only [full_depth,hq,D,closeBound] using closureWork_bound (full n w) q (n*w)
    change orderWork raw w L+n+g.length+((firstFactor n w).eliminate g).work+q.length+closureWork (full n w) q (n*w)≤_
    rw [hg,hq,List.length_cons,Nat.add_mul,one_mul]
    change _≤closeBound D r+(L.length*phaseBound n D+phaseBound n D)
    unfold phaseBound at ⊢
    change orderWork raw w L≤closeBound D r+L.length*phaseBound n D at ih
    unfold phaseBound at ih
    omega

def decisionWork (input:Vector (Vector ℤ n) r) (B p:ℕ) (L:List ℕ) (f:Dense n p) :=
  let w:=workingWidth n B p
  let raw (i:Fin r) (s:Fin n):=input[i][s]
  let v:=(orders raw w L).map (project (show p≤w by dsimp [w,workingWidth];omega))
  let out:=(full n p).eliminate v
  r*n+orderWork raw w L+v.length+out.work+scanWork out.rows f+1

theorem decisionWork_bound (input:Vector (Vector ℤ n) r) (B p:ℕ) (L:List ℕ) (f:Dense n p) :
    let D:=n*workingWidth n B p
    let E:=n*p
    decisionWork input B p L f≤r*n+closeBound D r+L.length*phaseBound n D+D+elimBound E D+3*E+1 := by
  let w:=workingWidth n B p
  let raw (i:Fin r) (s:Fin n):=input[i][s]
  let D:=n*w
  let E:=n*p
  let v:=(orders raw w L).map (project (show p≤w by dsimp [w,workingWidth];omega))
  have hv:v.length=D := by rw [List.length_map,orders_length]
  have ho : orderWork raw w L≤closeBound D r+L.length*phaseBound n D := orderWork_bound raw w L
  have he:((full n p).eliminate v).work≤elimBound E D := by
    simpa only [elimBound,full_depth,hv,E] using (full n p).work_bound v
  have hs:scanWork ((full n p).eliminate v).rows f≤3*E := by
    simpa only [Flag.length_rows,full_depth,E] using scanWork_bound ((full n p).eliminate v).rows f
  change r*n+orderWork raw w L+v.length+((full n p).eliminate v).work+scanWork ((full n p).eliminate v).rows f+1≤_
  rw [hv]
  change _≤r*n+closeBound D r+L.length*phaseBound n D+D+elimBound E D+3*E+1
  omega

#print axioms orderWork_bound
#print axioms decisionWork_bound

end Paper7.PromisePrecision.Dense
