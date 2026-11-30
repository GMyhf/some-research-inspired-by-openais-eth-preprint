import Paper7.AlgebraPermissionBridgeGateSearch

/-! A run uses the actual Boolean leaf, the actual bridge scan, the
computed side mask, and an ordinary finite-width multiplier. Every node
prepays its bounded local matrix and control work. -/
namespace Paper7.PermissionBridgeChargedRun
open Finset WordSimulation BinaryPanel PermissionBridgeReach PermissionBridgeFind PermissionBridgeGateNode
  PermissionBridgeGateSearch PermissionBridgeGateReach PermissionBridgeGateLeaf PermissionBridgeSplit
  PermissionBridgeArithmetic PermissionBridgeWords

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)

def credit (k:ℕ)(q:Work α):Work α:=⟨q.answer,k+q.gates⟩

def multiply (B x y:ℕ):Work ℕ:=word (bind .mul (literal (I:=Unit) B x) (literal B y)) (fun _=>false)

theorem mul_value {B x y:ℕ}(room:x*y<2^B):(multiply B x y).answer=x*y:=by
  have eq: (bind .mul (literal (I:=Unit) B x) (literal B y)).run (fun _=>false)=enc B (x*y:ℕ):=by
    rw [Nat.cast_mul];exact bind_run .mul _ _ _ (literal_run ..) (literal_run ..)
  change decode _=_;rw [eq];exact read _ room

theorem mul_size (B x y:ℕ):(multiply B x y).gates≤3*B+gateBudget B:=by
  have h:=bind_cost .mul (literal (I:=Unit) B x) (literal B y)
  simp only [literal_cost] at h
  change _+B≤_;omega

def combine (B:ℕ)(l r:Work (Option ℕ)):Work (Option ℕ):=
  match l.answer,r.answer with
  | some x,some y=>let p:=multiply B x y;⟨some p.answer,l.gates+r.gates+p.gates⟩
  | _,_=>⟨none,l.gates+r.gates⟩

theorem combined {B:ℕ}(l r:Work (Option ℕ))(room : ∀ (x y : ℕ), (l.answer = some x) → (r.answer = some y) → x*y < 2^B):
    (combine B l r).answer=(l.answer.bind (fun x=>r.answer.bind (fun y=>some (x*y)))):=by
  cases hx:l.answer <;> cases hy:r.answer <;> simp only [combine,hx,hy,Option.bind_none,Option.bind_some]
  next x y=>exact congrArg some (mul_value (room x y hx hy))

theorem combine_cost (B:ℕ)(l r:Work (Option ℕ)):(combine B l r).gates≤l.gates+r.gates+(3*B+gateBudget B):=by
  cases hx:l.answer <;> cases hy:r.answer <;> simp only [combine,hx,hy] <;> first | exact Nat.le_add_right .. | exact Nat.add_le_add_left (mul_size ..) _

def allowance (n w:ℕ):ℕ:=nodeBudget n w+searchBudget n+cutBudget n
def perNode (n w:ℕ):ℕ:=allowance n w+(3*w+gateBudget w)

theorem monotone {n m w v:ℕ}(nm:n≤m)(wv:w≤v):perNode n w≤perNode m v:=by
  unfold perNode allowance nodeBudget searchBudget cutBudget passBudget atMost gateBudget;gcongr

abbrev Call : Type 1 := {X : Type} → [Fintype X] → [LinearOrder X] → Graph X → X → X → Work (Option ℕ)

def step (N:ℕ)(rec_:Call)(a d:V)(C:Cut G a):Work (Option ℕ):=
  if hd:d∈C.S then ⟨some 0,0⟩
  else if G C.u.val C.v.val then
    combine (width N) (rec_ (restricted G) (⟨a,C.start⟩:C.S) C.u)
      (rec_ (restricted G) C.v (⟨d,hd⟩:{x//x∉C.S}))
  else ⟨some 0,0⟩

def execute (N:ℕ): (fuel:ℕ) → {V:Type} → [Fintype V] → [LinearOrder V] → Graph V → V → V → Work (Option ℕ)
  | 0,_,_,_,G,a,d=>classify G N a d
  | f+1,V,_,_,G,a,d=>
    let l:=classify G N a d
    let n:=Fintype.card V
    let spent:=l.gates+(pairs V).length*((flags (n:=n) none).length+1)+cutBudget n
    credit spent <| match l.answer with
    | some x=>⟨some x,0⟩
    | none=>match search G with
      | none=>⟨none,0⟩
      | some e=>step G N (@execute N f) a d (cut G a e.val.1 e.val.2 e.property)

theorem correct (N f:ℕ):∀{V:Type}[Fintype V][LinearOrder V](G:Graph V)(a d:V),Fintype.card V≤N→
    (execute N f G a d).answer=(PermissionBridgeEvaluator.run f G a d).answer:=by
  induction f with
  | zero=>intro V _ _ G a d fit;exact classified G N a d fit
  | succ f ih=>
    intro V _ _ G a d fit
    simp only [execute,credit,PermissionBridgeEvaluator.run,classified G N a d fit,searched,cut_eq]
    cases unknown:PermissionBridgeLeaf.leaf G a d with
    | some _=>rfl
    | none=>
      cases eq:find G with
      | none=>rfl
      | some e=>
        let C:=orient G a e.val.1 e.val.2 e.property
        simp only [step]
        split
        next=>rfl
        next outside=>
          split
          next arc=>
            let Ga:Graph C.S:=restricted G
            let Gd:Graph {x:V//x∉C.S}:=restricted G
            let a':C.S:=⟨a,C.start⟩
            let d':{x:V//x∉C.S}:=⟨d,outside⟩
            have sm:=smaller G a C
            have el:=ih Ga a' C.u (sm.1.le.trans fit)
            have er:=ih Gd C.v d' (sm.2.le.trans fit)
            change (combine _ (execute N f Ga a' C.u) (execute N f Gd C.v d')).answer=_
            rw [combined]
            · rw [el,er];rfl
            · intro x y hx hy
              have left:=PermissionBridgeEvaluator.sound f Ga a' C.u x (el ▸ hx)
              have right:=PermissionBridgeEvaluator.sound f Gd C.v d' y (er ▸ hy)
              have big:=PermissionBridgeEvaluator.large G a d unknown
              have product_:=PermissionBridgeSplit.product G C.S C.u C.v C.crossing a d C.start outside (by omega) arc
              rw [left,right,←product_];exact PermissionBridgeWords.path_count G a d N fit
          next=>rfl

#print axioms mul_value
#print axioms combine_cost
#print axioms correct
end Paper7.PermissionBridgeChargedRun
