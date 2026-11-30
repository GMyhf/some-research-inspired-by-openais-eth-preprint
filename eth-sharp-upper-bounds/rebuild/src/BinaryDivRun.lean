import BinaryDivLoop

namespace SharpETH.GeneralSender.DivLoop
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open Paper7.CircuitLanguages
open Paper7.ReductionLanguages (Decider)
open DivTick

def num : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*num bs

def high (initial : Nat) (xs : List Bool) := xs.foldl (fun a b=>2*a+b.toNat) initial

theorem tick_equation (s : State) :
    s.d.val*(decide (s.d.val≤s.tick.total)).toNat+s.rem=s.tick.total := by
  by_cases h:s.tick.total<s.d.val
  · simp [State.rem,Nat.mod_eq_of_lt h,not_le_of_gt h]
  · have ge := Nat.le_of_not_gt h
    have near : s.tick.total-s.d.val<s.d.val := by
      have bound : s.tick.total<2*s.d.val := rem_small s.tick
      omega
    simp [State.rem,ge,Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt near]

theorem preserves (s : State) :
    high (s.d.val*num s.q+s.r.val) s.rest =
      high (s.next.d.val*num s.next.q+s.next.r.val) s.next.rest := by
  cases h:s.rest with
  | nil =>
    have em : s.rest.isEmpty = true := by simp [h]
    rw [State.next,if_pos em,h]
  | cons b bs =>
    have eq := tick_equation s
    have val : ((s.rem : Nat):Word s.w).val=s.rem := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (s.rem_lt.trans_le s.cap)]
    have total : s.tick.total=2*s.r.val+b.toNat := by simp [State.tick,Tick.total,h]
    have em : ¬s.rest.isEmpty = true := by simp [h]
    rw [State.next,if_neg em]
    simp only [h,List.tail_cons,val,num]
    unfold high
    simp only [List.foldl_cons]
    congr 1
    calc
      _ = 2*(s.d.val*num s.q)+(s.d.val*(decide (s.d.val≤s.tick.total)).toNat+s.rem) := by omega
      _ = _ := by ring

theorem preserved (s : State) (j : Nat) :
    high (s.d.val*num s.q+s.r.val) s.rest =
      high ((advance s j).d.val*num (advance s j).q+(advance s j).r.val) (advance s j).rest := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih.trans (preserves _)

structure Job where
  w : Nat
  d : Word (w+1)
  digits : List Bool
  positive : 0<d.val
  cap : d.val≤2^w

def Job.src (s : Job) := pair (tally s.w) (pair (encode (s.w+1) s.d) s.digits)
def Job.init (s : Job) : State := ⟨s.w,0,s.d,s.digits,[],by simpa using s.positive,s.cap⟩
def Job.done (s : Job) : State := advance s.init (s.digits.length+1)
def Job.out (s : Job) := pair s.done.q (encode s.done.w s.done.r)

theorem keeps_d (s : State) (j : Nat) : (advance s j).d.val=s.d.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (advance s j).next.d.val=s.d.val
    by_cases h:(advance s j).rest.isEmpty
    · rw [State.next,if_pos h]; exact ih
    · rw [State.next,if_neg h]; exact ih

theorem divrem (s : Job) :
    num s.done.q = high 0 s.digits / s.d.val ∧
    s.done.r.val = high 0 s.digits % s.d.val := by
  have e := preserved s.init (s.digits.length+1)
  have empty : s.done.rest=[] := by
    unfold Job.done
    rw [(trajectory _ _).2.1]
    change s.digits.drop (s.digits.length+1)=[]
    simp
  have d : s.done.d.val=s.d.val := keeps_d _ _
  have inv := s.done.small
  rw [d] at inv
  change high (s.d.val*num []+(0:Word s.w).val) s.digits =
    high (s.done.d.val*num s.done.q+s.done.r.val) s.done.rest at e
  simp only [num,Nat.mul_zero,ZMod.val_zero,Nat.zero_add] at e
  rw [empty,d] at e
  change high 0 s.digits=s.d.val*num s.done.q+s.done.r.val at e
  constructor
  · rw [e,Nat.add_comm,Nat.add_mul_div_left _ _ s.positive,Nat.div_eq_of_lt inv,Nat.zero_add]
  · rw [e,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt inv]

theorem setup : Prints Job.src (fun s=>s.init.file) := by
  let a := copy Job.src
  have zero : Prints Job.src (fun s=>encode s.w (0:Word s.w)) := by
    apply (a.first.then_ (substitute (fun s : Job=>tally s.w) (fun _=>[false]))).congr
    intro s
    simp [tally,←List.map_eq_flatMap,encode,low_digits,List.ofFn_const]
  exact a.first.both (a.second.first.both (zero.both (a.second.second.both (constant Job.src []))))

theorem total_division : Computes Job.src Job.out := by
  have p := setup.computes.then_ (loop_computes.reindex Job.init)
  change Computes Job.src (fun s=>s.done.file) at p
  let w := fun s : Job=>tally s.done.w
  let rem := fun s : Job=>encode s.done.w s.done.r
  let fields : Prints (fun s : Job=>s.done.file)
      (fun s=>pair (encode (s.done.w+1) s.done.d) (pair (rem s) (pair s.done.rest s.done.q))) :=
    snd_ w _
  exact p.then_ (fields.second.second.second.both fields.second.first).computes

theorem quotient_width (s : Job) : s.done.q.length=s.digits.length := by
  have h := (trajectory s.init (s.digits.length+1)).2
  change s.done.rest=s.digits.drop (s.digits.length+1) ∧
    s.done.rest.length+s.done.q.length=s.digits.length+0 at h
  have e : s.done.rest=[] := by rw [h.1]; simp
  simpa [e] using h.2

/-- Same physical call supplies exact output, polynomial clock and head bound,
plus mathematical div/rem semantics and preserved quotient width. -/
theorem measured_division :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ s : Job,
      ∃ t ≤ C*(s.src.length+1)^e,
        FileCall.Returns D o (Fields.word s.src) (Fields.word s.out) t
          (C*(s.src.length+1)^e) ∧
        num s.done.q = high 0 s.digits / s.d.val ∧
        s.done.r.val = high 0 s.digits % s.d.val ∧ s.done.q.length=s.digits.length := by
  obtain ⟨D,o,C,e,h⟩ := total_division
  refine ⟨D,o,C,e,?_⟩
  intro s
  obtain ⟨t,ht,run_⟩ := h s
  exact ⟨t,ht,run_,(divrem s).1,(divrem s).2,quotient_width s⟩

#print axioms divrem
#print axioms total_division
#print axioms measured_division
end SharpETH.GeneralSender.DivLoop
