import Paper7.CircuitBlocksHybridOriginal

/-! Replace each nonnegative block count by the existence of a private
extension. The contracted number counts compatible boundary assignments;
it is positive exactly when the original circuit has an accepting input. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

abbrev Given:=Hybrid.Given
def hit (x:Given) (i:Fin (x.p.L+x.p.R)) (bs:Files.Word):Bool:=decide (0<x.p.amount_ i bs)
def sign (x:Given):Sign x.p.data:=fun _ _=>false
def magnitude (x:Given):Magnitude x.p.data:=fun i bs=>[hit x i bs]
def localValue (x:Given):Entry x.p.data:=fun i bs=>((hit x i bs).toNat:ℤ)
def spins (x:Given) (σ:Fin x.p.M→Bool) (i:Fin (x.p.L+x.p.R)):Files.Word:=(Question.mk x.p σ i).spins
def count (x:Given):ℕ:=∑σ:Fin x.p.M→Bool,∏i:Fin (x.p.L+x.p.R),(hit x i (spins x σ i)).toNat
def fullCount (x:Given):ℕ:=∑σ:Fin x.p.M→Bool,∏i:Fin (x.p.L+x.p.R),x.p.amount_ i (spins x σ i)

theorem decoded (x:Given):entries (sign x) (magnitude x)=localValue x:=by
  funext i bs
  change (NativeJetBinaryPower.exponent [hit x i bs]:ℤ)=((hit x i bs).toNat:ℤ)
  cases hit x i bs <;>rfl

theorem value_at (x:Given) (f:Entry x.p.data) (σ:Fin x.p.M→Bool) (i:Fin (x.p.L+x.p.R)):
    value x.p.data f i σ=f i (spins x σ i):=by
  have same:=(combined_port (problem ⟨x.p.data,3,x.source⟩ f).geom (fun _ bs=>bs) σ i).symm
  rw [actual_value ⟨x.p.data,3,x.source⟩ f i σ,same]
  rfl

theorem contract (x:Given):NativeNetwork.contraction (network x.p.data (entries (sign x) (magnitude x)))=(count x:ℤ):=by
  rw [decoded,←integer_value]
  unfold NativeIntegerMonomial.contraction count
  simp only [Nat.cast_sum,Nat.cast_prod]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro i _
  exact value_at x (localValue x) σ i

theorem full_count (x:Given):fullCount x=x.p.count:=by
  have old:=accepted x.p
  have original:NativeNetwork.contraction (network x.p.data (entries x.p.sign x.p.mag))=(fullCount x:ℤ):=by
    rw [←integer_value]
    unfold NativeIntegerMonomial.contraction fullCount
    simp only [Nat.cast_sum,Nat.cast_prod]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.prod_congr rfl
    intro i _
    rw [value_at,Deployment.decoded]
  exact Int.ofNat_inj.mp (original.symm.trans old)

theorem bit_positive (a:ℕ):0<(decide (0<a)).toNat↔0<a:=by
  by_cases h:0<a <;>simp [h]

theorem positive_count (x:Given):0<count x↔0<x.p.count:=by
  rw [←full_count]
  unfold count fullCount
  simp only [Finset.sum_pos_iff,Finset.mem_univ,true_and]
  apply exists_congr
  intro σ
  simp only [Nat.pos_iff_ne_zero,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  apply forall_congr'
  intro i
  exact (Nat.pos_iff_ne_zero).symm.trans ((bit_positive _).trans Nat.pos_iff_ne_zero)

theorem count_bound (x:Given):count x≤2^x.p.M:=by
  have each (σ:Fin x.p.M→Bool):(∏i:Fin (x.p.L+x.p.R),(hit x i (spins x σ i)).toNat)≤1:=by
    apply Finset.prod_le_one (fun _ _=>Nat.zero_le _)
    intro i _
    cases hit x i (spins x σ i) <;>decide
  have total:=Finset.sum_le_sum (fun (σ:Fin x.p.M→Bool) (_:σ∈Finset.univ)=>each σ)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] using total

theorem satisfiable (x:Given):0<count x↔∃b:Fin x.p.w→Bool,x.p.P.run (TruthCNF.Gate.value b) x.p.output=true:=by
  rw [positive_count]
  change 0<Nat.card {b:Fin x.p.w→Bool//x.p.P.run (TruthCNF.Gate.value b) x.p.output=true}↔_
  rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  exact nonempty_subtype

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.contract
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.satisfiable
