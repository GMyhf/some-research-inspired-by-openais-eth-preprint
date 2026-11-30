import Paper7.FourCloneMomentOriginalWeights
import Paper7.FourCloneMomentAcquisitionBound

/-! Actual local column weights can be evaluated as nonnegative natural
numbers independently of the native word modulus. The only signed
coefficient in the real zero-probe wiring is the negative binomial,
so the matched true weight is one plus its magnitude. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativePackets NativeTiles NativeNetwork
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r) (g:Fin r)
def selectedCol (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):Prop:=
  let q:=(OldColumns.map_ F O g).symm ⟨v,e⟩;Routing.occurs O.tiles (Kernel.last a) q.1 g q.2
def natWeight (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):ℕ:=
  (colAccept G regular σ v.val (OldColumns.extend (N:=network G regular R σ) v.val x)).toNat*
    ∏e:OldColumns.Port v.val,if selectedCol G regular σ F O g v e ∧ x e=true then 1+(Kernel.binomial a).natAbs else 1
theorem literal_weight (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):
    OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R) v x=(natWeight G regular σ F O g v x:R):=by
  classical
  unfold natWeight OldColumns.weight
  rw [Nat.cast_mul,Nat.cast_prod];apply congrArg₂ (·*·)
  · change numeral _=_
    cases colAccept G regular σ v.val (OldColumns.extend (N:=network G regular R σ) v.val x) <;> simp [numeral]
  · apply Finset.prod_congr rfl;intro e _
    have lift:((Kernel.binomial a).natAbs:R)=-(Kernel.binomial a:R):=by simp [Kernel.binomial]
    change (if selectedCol G regular σ F O g v e then (if x e then 1-(Kernel.binomial a:R) else 1) else 1)=_
    by_cases at_:selectedCol G regular σ F O g v e <;>cases h:x e <;>simp [at_,lift,sub_eq_add_neg]
def witness (u:Column G):Bool:=match u with |.inr (.inl v)=>σ v|_=>true
theorem locally_satisfiable (u:Column G):
    colAccept G regular σ u (fun _=>witness G σ u)=true:=by
  rcases u with u|u
  · apply decide_eq_true;intro _ _;rfl
  · rcases u with v|u
    · exact decide_eq_true rfl
    · rcases u with e|v <;>rfl
theorem local_positive (v:OldColumns.Old F O g):∃x,0<natWeight G regular σ F O g v x:=by
  let label:=witness G σ v.val
  refine ⟨(fun _=>label),?_⟩
  have eq_:colAccept G regular σ v.val (OldColumns.extend (N:=network G regular R σ) v.val (fun _=>label))=true:=by
    apply (col_local G regular σ v.val _ (fun _=>label) ?_).trans (locally_satisfiable G regular σ v.val)
    intro e he;unfold OldColumns.extend;rw [dif_pos (show (network G regular R σ).right e=v.val from he)]
  unfold natWeight;rw [eq_,Bool.toNat_true,one_mul]
  apply Finset.prod_pos;intro e _;split <;>omega
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.literal_weight
#print axioms Paper7.FourCloneMoment.CNF.local_positive
