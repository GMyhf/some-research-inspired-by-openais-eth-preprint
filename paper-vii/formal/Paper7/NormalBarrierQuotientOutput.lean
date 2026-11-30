import Paper7.NormalBarrierQuotientWinner

/-! A materialized minimum quotient: its rank, one packed bit column
per original coordinate and its complete table in binary index order.
The output table reads only the selected slice already in memory. -/

namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices LinearMap BinaryBasis

def sameKey (a b : X d) : Bool := (List.finRange d).all (fun i => a i=b i)

theorem sameKey_iff (a b : X d) : sameKey a b=true ↔ a=b := by
  simp only [sameKey,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact funext_iff.symm

def tableBit (data : Bundle k) (y : X data.basis.length) : Bool :=
  match (List.ofFn (order k)).find? (fun a => sameKey (matrix data.basis a) y) with
  | none => false
  | some a => decide (FastWalsh.get data.truth a=1)

theorem tableBit_correct (h : X k → Bool) (a : X k) :
    tableBit (acquire h) (matrix (acquire h).basis a)=h a := by
  let data := acquire h
  let A := matrix data.basis
  have expected (z : X k) (eq : A z=A a) : h z=h a := by
    have inK : z-a∈ker (actualMap h (order k)) := mem_ker.mpr ((map_sub A z a).trans (sub_eq_zero.mpr eq))
    rw [actual_kernel] at inK
    exact bit_eq ((quotient_kernel h _ _).mpr inK)
  change tableBit data (A a)=h a
  unfold tableBit
  change (match (List.ofFn (order k)).find? (fun v => sameKey (A v) (A a)) with
    | none => false | some z => decide (FastWalsh.get data.truth z=1))=h a
  cases eq : (List.ofFn (order k)).find? (fun v => sameKey (A v) (A a)) with
  | none =>
    have bad := List.find?_eq_none.mp eq a (List.mem_ofFn.mpr ((order k).surjective a))
    have yes := (sameKey_iff (A a) (A a)).mpr rfl
    rw [yes] at bad
    contradiction
  | some z =>
    have yes := List.find?_some eq
    have same := expected z ((sameKey_iff ..).mp yes)
    change decide (FastWalsh.get (acquire h).truth z=1)=h a
    rw [(acquire_exact h).1]
    dsimp only [indicator]
    rw [same]
    cases h a <;> rfl

structure Output (w : ℕ) where
  rank : ℕ
  columns : Vector (Row rank) w
  truth : Vector Bool (2^rank)

def outputMap (o : Output w) : X w →ₗ[F] X o.rank :=
  LinearMap.pi (fun j => form (packed (fun i : Fin w => entry (o.columns[i.val]'i.isLt) j)))

def outputBit (o : Output w) (x : X w) :=
  o.truth[((numbered o.rank).symm (outputMap o x)).val]'((numbered o.rank).symm (outputMap o x)).isLt

def materialize (data : Bundle k) (shifts : Vector (X k × ℕ) w) : Output w :=
  let cols := Vector.ofFn (fun i : Fin w => packed (matrix data.basis (shifts[i.val]'i.isLt).1))
  let table := Vector.ofFn (fun j => tableBit data (numbered data.basis.length j))
  ⟨data.basis.length,cols,table⟩

theorem materialize_map (data : Bundle k) (C : X w → Bool) (T : X k →ₗ[F] X w) :
    outputMap (materialize data (columns C T))=(matrix data.basis).comp (lift C T) := by
  apply (Pi.basisFun F (Fin w)).ext
  intro i
  funext j
  have col : lift C T (Pi.basisFun F (Fin w) i)=((columns C T)[i.val]'i.isLt).1 := by
    funext t
    exact (unit_value _ _).trans (entry_packed _ _)
  change form (packed _) (Pi.basisFun F (Fin w) i)=_
  rw [unit_value,entry_packed]
  change entry (materialize data (columns C T)).columns[i.val] j=matrix data.basis (lift C T (Pi.basisFun F (Fin w) i)) j
  rw [col]
  simp only [materialize,Vector.getElem_ofFn,entry_packed]

theorem materialize_bit (data : Bundle k) (shifts : Vector (X k × ℕ) w) (x : X w) :
    outputBit (materialize data shifts) x=tableBit data (outputMap (materialize data shifts) x) := by
  unfold outputBit
  simp only [materialize,Vector.getElem_ofFn]
  exact congrArg (tableBit data) ((numbered data.basis.length).apply_symm_apply _)

theorem materialize_exact (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T)) :
    let data := acquire (C ∘ T)
    let out := materialize data (columns C T)
    out.rank=dimension C ∧ Function.Surjective (outputMap out) ∧ ∀x,outputBit out x=C x := by
  let h := C ∘ T
  let data := acquire h
  let result := materialize data (columns C T)
  have correct (x : X w) : signature C T (lift C T x)=quotient C x := DFunLike.congr_fun (lift_exact C T onto) x
  have link (x : X w) : outputMap result x=matrix data.basis (lift C T x) := DFunLike.congr_fun (materialize_map ..) x
  refine ⟨((acquire_exact h).2.2.1).trans ((score_full ..).mpr onto),?_,?_⟩
  · intro y
    obtain ⟨a,hit⟩ := actual_onto h (order k) y
    refine ⟨T a,?_⟩
    rw [link,←hit]
    have kerEq := (actual_kernel h (order k)).trans (full_kernel C T onto)
    have zero : lift C T (T a)-a∈ker (signature C T) := mem_ker.mpr (by rw [map_sub,correct]; exact sub_self _)
    rw [←kerEq,mem_ker,map_sub,sub_eq_zero] at zero
    exact zero
  · intro x
    change outputBit (materialize data (columns C T)) x=C x
    rw [materialize_bit,link]
    exact (tableBit_correct h _).trans (bit_eq (correct x))

def defaultOutput (w : ℕ) : Output w := ⟨0,Vector.replicate w (packed 0),Vector.replicate _ false⟩

variable (K : Type) [Field K] [Fintype K] [Algebra F K]

noncomputable def recover (A : X k ≃ₗ[F] K) (C : X w → Bool) : Output w :=
  match (chooseSlices K A C).best with
  | none => defaultOutput w
  | some (b,data) => materialize data (columns C (slice K A b))

theorem recover_exact (A : X k ≃ₗ[F] K) (C : X w → Bool) (hw : 0<w)
    (field : (2^(dimension C)-1)*(w-1)<Fintype.card K) :
    let out := recover K A C
    out.rank=dimension C ∧ Function.Surjective (outputMap out) ∧
    (∀x,outputBit out x=C x) ∧ ∀(r : ℕ) (L : X w →ₗ[F] X r) (g : X r → Bool),C=g ∘ L → out.rank≤r := by
  obtain ⟨b,data,found,eq,onto⟩ := chooseSlices_winner K A C hw field
  have chosen : recover K A C=materialize (acquire (C ∘ slice K A b)) (columns C (slice K A b)) := by
    unfold recover; rw [found,eq]
  dsimp only
  rw [chosen]
  obtain ⟨dim,surj,correct⟩ := materialize_exact C (slice K A b) onto
  exact ⟨dim,surj,correct,fun _ L g yes => dim.le.trans (smallest C L g yes)⟩

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.recover_exact
