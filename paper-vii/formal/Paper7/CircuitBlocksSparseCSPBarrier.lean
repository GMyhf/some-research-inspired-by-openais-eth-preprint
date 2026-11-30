import Paper7.CircuitBlocksSparseCSPNumbered
import Paper7.QueryBarrier

/-! A single full-arity sparse-CSP predicate realizes the zero table and every
one-spike table. A correct adaptive black-box algorithm must inspect every
one of the 2^w distinct original predicate addresses on the zero instance. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary.Deployment QueryBarrier

def single (w:ℕ):Shape:=⟨w,1,w,id,fun _=>0⟩
def singlePred (F:(Fin w→Bool)→Bool) : Predicates (single w) := fun _ xs=>F (bits xs)

theorem whole_scope (w:ℕ) (j:Fin 1) : (single w).scope j=List.finRange w:=by
  fin_cases j;simp [Shape.scope,Shape.occurrences,single]

theorem single_correct (F:(Fin w→Bool)→Bool) (a:Fin w→Bool) :
    (single w).valid (singlePred F) a ↔ F a=true := by
  have args_ : (List.finRange w).map a=List.ofFn a := by rw [List.ofFn_eq_map]
  unfold Shape.valid
  simp only [whole_scope,args_,singlePred,bits_ofFn]
  exact ⟨fun h=>h (0:Fin 1),fun h _=>h⟩

theorem single_positive (F:(Fin w→Bool)→Bool) : 0<(single w).count (singlePred F) ↔ ∃a,F a=true := by
  classical
  rw [Shape.count,Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨a,ok⟩⟩=>⟨a,(single_correct F a).mp ok⟩,fun ⟨a,ok⟩=>⟨⟨a,(single_correct F a).mpr ok⟩⟩⟩

theorem black_box {β:Type} (w:ℕ) (t:Protocol (Fin w→Bool) β) (priced:t.Priced 1)
    (right:∀F,t.eval F=true ↔ 0<(single w).count (singlePred F)) :
    t.footprint zeroTable=Finset.univ ∧ (2:ℝ)^w≤t.cost zeroTable := by
  have zero:t.eval zeroTable=false:=Bool.eq_false_iff.mpr (fun h=>by
    obtain ⟨a,bad⟩:=(single_positive _).mp ((right _).mp h);cases bad)
  have yes (a:Fin w→Bool) : t.eval (singletonTable a)=true :=
    (right _).mpr ((single_positive _).mpr ⟨a,by simp [singletonTable]⟩)
  refine ⟨exact_zero_footprint t zero yes,?_⟩
  have fee:=deterministic_cost_lower_bound t 1 (by norm_num) priced zero yes
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,one_mul] using fee

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.black_box
