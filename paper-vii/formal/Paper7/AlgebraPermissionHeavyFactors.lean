import Paper7.AlgebraPermissionHeavyRoute
import Paper7.AlgebraPermissionGlobalResponse

/-! Every grouped source product on the adaptive single-route cube
separates on one physical analysis split, irrespective of coordinate.
Transfer a full integral matrix or its exact middle-weight slice. -/
namespace Paper7.PermissionHeavyFactors

open Finset CopyCuts PermissionHeavyRoute PermissionSubcubeFactors PermissionDegree
  PermissionBundleFrame PermissionProbeTranscript HeavyWords
open scoped BigOperators Classical

variable {N k K u t:ℕ} {A O:Type} [Fintype A] [DecidableEq A]
  {P:Program (Edge N) K O} {hist:Frame (Edge N) K×O} {root:Fin N}
  {word:Port N K→Word u A} {a b:Word u A} (w:Witness (k:=k) P hist root word a b)

def setting (x y:Side k) := w.cube.inputs (SwitchRank.signs (fun _=>true) x y)

omit [Fintype A] [DecidableEq A] in
theorem models (x y:Side k) : countCNF root (setting w x y)=DecisionMinor.number (fun _=>true) x y :=
  w.models _

omit [Fintype A] [DecidableEq A] in
theorem localizes (i:Fin (u+1)) (l:A) (x y x' y':Side k) (ex:l=a i → x=x') (ey:l≠a i → y=y')
    (p:Port N K) (owns:word p i=l) : setting w x y p=setting w x' y' p := by
  by_cases marked:∃t,w.cube.pin t=p
  · obtain ⟨⟨j,v⟩,rfl⟩:=marked
    have sig:=congrFun (w.marks j v) i
    simp only [setting,w.cube.live]
    cases v
    · have eq : l=a i := owns.symm.trans sig
      rw [ex eq]
      rfl
    · have ne : l≠a i := fun h=>w.separated i (h.symm.trans (owns.symm.trans sig))
      rw [ey ne]
      rfl
  · exact w.cube.frozen _ _ _ (fun t h=>marked ⟨t,h⟩)

variable (coord:Fin t→Fin (u+1))

theorem realized {H:Type} [CommMonoid H] (f:PermissionGlobalResponse.Factors word coord H) :
    ∃left right:Side k→Fin t→H, ∀x y j,
      entrances word coord f (setting w x y) j=left x j*right y j := by
  let value (j:Fin t) (l:A) (x y:Side k):=f j l (fun p=>setting w x y p.val)
  let zero:Side k:=fun _=>false
  let left (x:Side k) (j:Fin t):=value j (a (coord j)) x zero
  let right (y:Side k) (j:Fin t):=∏l∈univ.erase (a (coord j)),value j l zero y
  refine ⟨left,right,fun x y j=>?_⟩
  have fst:value j (a (coord j)) x y=left x j:=by
    apply congrArg (f j _)
    funext p
    exact localizes w _ _ _ _ _ _ (fun _=>rfl) (fun h=>(h rfl).elim) _ p.property
  have rest (l:A) (hl:l∈univ.erase (a (coord j))) : value j l x y=value j l zero y := by
    apply congrArg (f j _)
    funext p
    exact localizes w _ _ _ _ _ _ (fun h=>((mem_erase.mp hl).1 h).elim) (fun _=>rfl) _ p.property
  change (∏l,value j l x y)=_
  rw [←mul_prod_erase univ (fun l=>value j l x y) (mem_univ (a (coord j))),fst]
  exact congrArg (fun z=>left x j*z) (prod_congr rfl rest)

def Parity {F:Type} [NatCast F] (out:(Port N K→Bool)→F) : Prop :=
  ∀x y:Side k,out (setting w x y)=(countCNF root (setting w x y):F)

def Promised {F:Type} [NatCast F] (out:(Port N K→Bool)→F) : Prop :=
  ∀x y:DecisionMinor.Slice (Fin k) (k/2),let z:=setting w (DecisionMinor.bits x) (DecisionMinor.bits y)
    out z=(countCNF root z:F)

omit [Fintype A] [DecidableEq A] in
theorem transfer {R L F:Type} [CommRing R] [Field L] [Field F] (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
    (M:Matrix (Side k) (Side k) R) {h:ℕ} (rank:(φ.mapMatrix M).rank≤h) (out:(Port N K→Bool)→F)
    (res:∀x y,ψ (M x y)=out (setting w x y)) :
    ((2:F)=0 → Parity w out → 2^k≤h) ∧ (Promised w out → k.choose (k/2)≤h) := by
  constructor
  · intro two valid
    have full:=SwitchRank.integral_rank φ ψ inj two (fun _ : Fin k=>true) M (fun x y=>
      (res x y).trans ((valid x y).trans (congrArg (fun n:ℕ=>(n:F)) (models w x y))))
    simpa only [full,Fintype.card_fin] using rank
  · intro valid
    have minor:=DecisionMinor.rank_lower φ ψ inj (fun _ : Fin k=>true) (k/2) M (fun x y=>
      (res _ _).trans ((valid x y).trans (congrArg (fun n:ℕ=>(n:F)) (models w _ _))))
    simpa only [Fintype.card_fin] using minor.trans rank

#print axioms models
#print axioms localizes
#print axioms realized
#print axioms transfer
end Paper7.PermissionHeavyFactors
