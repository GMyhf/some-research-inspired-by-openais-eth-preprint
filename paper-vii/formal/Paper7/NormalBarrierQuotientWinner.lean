import Paper7.NormalBarrierQuotientShifts

/-! Evaluate each slice once and retain its truth table and extracted basis
only when its observed rank beats the candidate. Query, transform and
basis counters accumulate over the actual list of field parameters. -/

namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices BinaryBasis

structure Bundle (k : ℕ) where
  truth : FastWalsh.Table ℤ k
  basis : List (Item k)
  calls : ℕ
  adds : ℕ
  rowBits : ℕ

def acquire (h : X k → Bool) : Bundle k :=
  let t := FastWalsh.tabulate k (indicator h)
  let f := FastWalsh.transform t.1
  let obs := ((List.ofFn (order k)).filter (fun v => FastWalsh.get f.1 v≠0)).map packed
  let basis := buildWork obs
  ⟨t.1,basis.1,t.2,f.2,basis.2⟩

theorem acquire_exact (h : X k → Bool) :
    (∀x,FastWalsh.get (acquire h).truth x=indicator h x) ∧
    (acquire h).basis=actualBasis h (order k) ∧
    (acquire h).basis.length=dimension h ∧
    (acquire h).calls=2^k ∧ (acquire h).adds=k*2^k ∧
    (acquire h).rowBits≤2^k*(k*(1+3*k)+k) :=
  ⟨(FastWalsh.reads ..).1,rfl,actual_dimension ..,stage_costs ..⟩

structure Selection (B : Type) (k : ℕ) where
  best : Option (B × Bundle k)
  calls : ℕ
  adds : ℕ
  rowBits : ℕ

def choose (make : B → Bundle k) : List B → Selection B k
  | [] => ⟨none,0,0,0⟩
  | b::bs =>
    let r := choose make bs
    let this := make b
    let best := match r.best with
      | none => some (b,this)
      | some (z,prev) => if prev.basis.length<this.basis.length then some (b,this) else some (z,prev)
    ⟨best,r.calls+this.calls,r.adds+this.adds,r.rowBits+this.rowBits⟩

def BestSpec (make : B → Bundle k) (bs : List B) : Option (B × Bundle k) → Prop
  | none => bs=[]
  | some (b,data) => data=make b ∧ b∈bs ∧ ∀z∈bs,(make z).basis.length≤data.basis.length

theorem choose_spec (make : B → Bundle k) (bs : List B) : BestSpec make bs (choose make bs).best := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : (choose make bs).best with
    | none =>
      have eq : bs=[] := by rwa [h] at ih
      simp [choose,BestSpec,eq]
    | some out =>
      obtain ⟨z,prev⟩ := out
      rw [h] at ih
      obtain ⟨same,mem,high⟩ := ih
      by_cases better : prev.basis.length<(make b).basis.length
      · simp only [choose,h,better,if_true,BestSpec,List.mem_cons_self,true_and]
        exact fun x hx => by
          rcases List.mem_cons.mp hx with rfl | inTail
          · exact le_rfl
          · exact (high x inTail).trans better.le
      · simp only [choose,h,better,if_false,BestSpec]
        refine ⟨same,List.mem_cons_of_mem _ mem,fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | inTail
        · omega
        · exact high x inTail

theorem choose_cost (h : B → X k → Bool) (bs : List B) :
    (choose (fun b => acquire (h b)) bs).calls=bs.length*2^k ∧
    (choose (fun b => acquire (h b)) bs).adds=bs.length*(k*2^k) ∧
    (choose (fun b => acquire (h b)) bs).rowBits≤bs.length*(2^k*(k*(1+3*k)+k)) := by
  induction bs with
  | nil => simp [choose]
  | cons b bs ih =>
    obtain ⟨calls,adds,bits⟩ := (acquire_exact (h b)).2.2.2
    obtain ⟨oldCalls,oldAdds,oldBits⟩ := ih
    simp only [choose,calls,adds,oldCalls,oldAdds,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨trivial,trivial,Nat.add_le_add oldBits bits⟩

variable (K : Type) [Field K] [Fintype K] [Algebra F K]

def fieldList (A : X k ≃ₗ[F] K) : List K := (List.ofFn (order k)).map A

omit [Fintype K] in
theorem fieldList_mem (A : X k ≃ₗ[F] K) (z : K) : z∈fieldList K A := by
  obtain ⟨x,hx⟩ := A.surjective z
  exact List.mem_map.mpr ⟨x,List.mem_ofFn.mpr ((order k).surjective x),hx⟩

omit [Fintype K] in
theorem fieldList_size (A : X k ≃ₗ[F] K) : (fieldList K A).length=2^k := by
  rw [fieldList,List.length_map,List.length_ofFn,card_cube]

noncomputable def chooseSlices (A : X k ≃ₗ[F] K) (C : X w → Bool) :=
  choose (fun b => acquire (C ∘ slice K A b)) (fieldList K A)

theorem chooseSlices_winner (A : X k ≃ₗ[F] K) (C : X w → Bool) (hw : 0<w)
    (field : (2^(dimension C)-1)*(w-1)<Fintype.card K) :
    ∃b data,(chooseSlices K A C).best=some (b,data) ∧ data=acquire (C ∘ slice K A b) ∧
      Function.Surjective (signature C (slice K A b)) := by
  let make := fun b => acquire (C ∘ slice K A b)
  let bs := fieldList K A
  have property := choose_spec make bs
  cases hp : (choose make bs).best with
  | none =>
    have eq : bs=[] := by rwa [hp] at property
    have nz := fieldList_mem K A 0
    change (0:K)∈bs at nz
    rw [eq] at nz
    contradiction
  | some pair =>
    obtain ⟨b,data⟩ := pair
    rw [hp] at property
    obtain ⟨eq,_,highest⟩ := property
    obtain ⟨z,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ) (s:=bad K (quotient C)) (by
      rw [Finset.card_univ]; exact (bad_bound K (quotient C) (quotient_onto C) hw).trans_lt field)
    have onto : Function.Surjective (signature C (slice K A z)) := (slice_onto K (quotient C) z good).comp A.surjective
    have cmp := highest z (fieldList_mem K A z)
    rw [eq] at cmp
    change (acquire (C ∘ slice K A z)).basis.length≤(acquire (C ∘ slice K A b)).basis.length at cmp
    rw [(acquire_exact _).2.2.1,(acquire_exact _).2.2.1,(score_full C _).mpr onto] at cmp
    exact ⟨b,data,hp,eq,(score_full C _).mp (le_antisymm (score_cap ..) cmp)⟩

omit [Fintype K] in
theorem chooseSlices_cost (A : X k ≃ₗ[F] K) (C : X w → Bool) :
    (chooseSlices K A C).calls=(2^k)^2 ∧ (chooseSlices K A C).adds=2^k*(k*2^k) ∧
    (chooseSlices K A C).rowBits≤2^k*(2^k*(k*(1+3*k)+k)) := by
  simpa only [chooseSlices,fieldList_size,sq] using
    choose_cost (fun b => C ∘ slice K A b) (fieldList K A)

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.chooseSlices_winner
#print axioms Paper7.NormalBarrier.QuotientRecovery.chooseSlices_cost
