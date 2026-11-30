import Paper7.NormalBarrierSparseWalshCITransform

/-! The optional free coordinate is the first bit. Its nonconstant
frequency block vanishes and its constant block doubles. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery
open scoped BigOperators Classical

def dummy (C : X w→Bool) (x : X (w+1)) := C (x ∘ Fin.succ)
def zeroHead (w : ℕ) : X w ↪ X (w+1) := ⟨fun v=>Fin.cons (0:F) v,fun _ _ h=>funext (fun i=>congrFun h i.succ)⟩

theorem dummy_walsh (C : X w→Bool) (v : X (w+1)) :
    walsh (dummy C) v=if v 0=0 then 2*walsh C (v ∘ Fin.succ) else 0 := by
  let t:=(FastWalsh.tabulate w (indicator C)).1
  have read_t : FastWalsh.get t=indicator C := funext (FastWalsh.reads w (indicator C)).1
  have unroll : FastWalsh.get (.node t t)=indicator (dummy C) := by
    funext x;simp only [FastWalsh.get,ite_self,read_t];rfl
  rw [raw,←unroll,FastWalsh.step,read_t,←raw]
  split <;> ring

theorem dummy_support (C : X w→Bool) : support (dummy C)=(support C).map (zeroHead w) := by
  ext v
  rw [member,dummy_walsh,Finset.mem_map]
  by_cases z : v 0=0
  · rw [if_pos z]
    constructor
    · intro nz
      refine ⟨v ∘ Fin.succ,(member ..).mpr (fun h=>nz (by rw [h,mul_zero])),?_⟩
      change Fin.cons 0 (v ∘ Fin.succ)=v
      rw [←z];exact Fin.cons_self_tail v
    · rintro ⟨u,hu,rfl⟩
      have tail_id : (zeroHead w u) ∘ Fin.succ=u := by funext i;rfl
      rw [tail_id]
      exact mul_ne_zero (by decide) ((member ..).mp hu)
  · rw [if_neg z]
    constructor
    · exact fun h=>(h rfl).elim
    · rintro ⟨u,_,rfl⟩;exact (z rfl).elim

theorem embedded (C : X w→Bool) (v : X w) : walsh (dummy C) (zeroHead w v)=2*walsh C v := by
  rw [dummy_walsh,if_pos (show (zeroHead w v) 0=0 from rfl)];rfl

structure Padding (w : ℕ) where
  width : ℕ
  project : X width→X w
  embed : X w↪X width

def prepare (w : ℕ) : Padding w :=
  if Even w then ⟨w,id,Function.Embedding.refl _⟩
  else ⟨w+1,(fun x=>x ∘ Fin.succ),zeroHead w⟩
def extended (C : X w→Bool) := C ∘ (prepare w).project

def WellPrepared (p : Padding w) (C : X w→Bool) : Prop :=
  Even p.width ∧ w≤p.width ∧ p.width≤w+1 ∧
    support (C ∘ p.project)=(support C).map p.embed ∧
    (∀v,walsh (C ∘ p.project) (p.embed v)=(2:ℤ)^(p.width-w)*walsh C v) ∧
    (walsh (C ∘ p.project) 0=(2:ℤ)^(p.width-w)*(accepted C:ℤ))

theorem prepared (C : X w→Bool) :
    let p:=prepare w
    Even p.width ∧ w≤p.width ∧ p.width≤w+1 ∧
    support (extended C)=(support C).map p.embed ∧
    (∀v,walsh (extended C) (p.embed v)=(2:ℤ)^(p.width-w)*walsh C v) ∧
    (walsh (extended C) 0=(2:ℤ)^(p.width-w)*(accepted C:ℤ)) := by
  change WellPrepared (prepare w) C
  unfold prepare
  split
  next e =>
    simpa [WellPrepared,zero] using e
  next e =>
    have next : Even (w+1) := by rw [Nat.even_iff] at *;omega
    have ez : zeroHead w (0:X w)=0 := by funext i;refine Fin.cases ?_ (fun _=>?_) i <;> rfl
    unfold WellPrepared
    simp only [Nat.add_sub_cancel_left,pow_one]
    change Even (w+1) ∧ w≤w+1 ∧ w+1≤w+1 ∧ support (dummy C)=(support C).map (zeroHead w) ∧
      (∀v,walsh (dummy C) (zeroHead w v)=2*walsh C v) ∧ walsh (dummy C) 0=2*(accepted C:ℤ)
    refine ⟨next,by omega,le_rfl,dummy_support C,embedded C,?_⟩
    rw [←ez,embedded,zero]

theorem prepared_card (C : X w→Bool) : (support (extended C)).card=(TraceSlices.spectrum C).card := by
  rw [(prepared C).2.2.2.1,Finset.card_map,support_card]

theorem divide_count (C : X w→Bool) :
    walsh (extended C) 0/(2:ℤ)^((prepare w).width-w)=(accepted C:ℤ) := by
  rw [(prepared C).2.2.2.2.2]
  exact Int.mul_ediv_cancel_left _ (by positivity)

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.prepared
#print axioms Paper7.NormalBarrier.SparseWalshCI.divide_count
