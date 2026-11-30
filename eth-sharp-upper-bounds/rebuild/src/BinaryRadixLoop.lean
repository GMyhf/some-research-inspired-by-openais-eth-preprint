import BinaryRadixTick

namespace SharpETH.GeneralSender.Radix
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpUpper.Canonical.Loop (computes_trajectory)
open DivLoop

structure State where
  digit : Digit
  fuel : List Bool
  acc : List Bool

def State.file (s : State) := pair s.digit.src (pair s.fuel s.acc)
def State.payload (s : State) := encode s.digit.job.done.w s.digit.job.done.r
def State.next (s : State) : State :=
  if s.fuel.isEmpty then s else
    ⟨{s.digit with current:=s.digit.job.done.q},s.fuel.tail,s.acc++pair s.payload []⟩

theorem radix_step :
    Computes (fun s : State=>false::s.file) (fun s=>s.fuel.isEmpty::s.next.file) := by
  let src := fun s : State=>false::s.file
  let raw : Prints src State.file := dropOne (fun _=>false) State.file
  let x := raw.first
  let fuel := raw.second.first
  let acc := raw.second.second
  have args : Prints src (fun s : State=>pair (tally s.digit.w)
      (pair (encode (s.digit.w+1) s.digit.d) s.digit.current)) := x
  let old := args.second.first
  have reply := x.computes.then_ (actual_digit.reindex State.digit)
  change Computes src (fun s=>pair s.digit.job.done.q s.payload) at reply
  have pad : Prints src (fun s=>s.fuel.headD false::s.fuel.tail) := by
    apply (fuel.ifEmpty (constant src [false]) fuel).congr
    rintro ⟨_,rr,_⟩
    cases rr <;> simp
  let tail_ := pad.then_ (dropOne (fun s : State=>s.fuel.headD false) (fun s=>s.fuel.tail))
  have branch := (args.first.computes.both (old.computes.both reply.first)).both
    (tail_.computes.both (acc.computes.append (reply.second.both (constant src []).computes)))
  have use := SharpUpper.Canonical.Loop.Computes.selectEmpty fuel.computes raw.computes branch
  have updated : Computes src (fun s=>s.next.file) := by
    apply use.congr
    rintro ⟨d,rr,a⟩
    cases rr <;> rfl
  have stop : Prints src (fun s=>[s.fuel.isEmpty]) := by
    apply (fuel.ifEmpty (constant src [true]) (constant src [false])).congr
    rintro ⟨d,rr,a⟩
    cases rr <;> rfl
  exact stop.computes.append updated

def advance (s : State) : Nat → State
  | 0 => s
  | i+1 => (advance s i).next

private theorem plen (a b : List Bool) : (pair a b).length = 2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

theorem size_formula (s : State) :
    s.file.length=8*s.digit.w+2*s.digit.current.length+2*s.fuel.length+s.acc.length+10 := by
  simp only [State.file,Digit.src,plen,tally,List.length_replicate,encode_length]
  omega

theorem trajectory (s : State) (j : Nat) :
    (advance s j).digit.w=s.digit.w ∧
    (advance s j).digit.current.length=s.digit.current.length ∧
    (advance s j).fuel=s.fuel.drop j ∧
    (advance s j).acc.length≤s.acc.length+j*(2*s.digit.w+1) := by
  induction j with
  | zero => simp [advance]
  | succ j ih =>
    obtain ⟨w,c,f,a⟩ := ih
    have dr : s.fuel.drop (j+1) = (s.fuel.drop j).tail := by rw [←List.drop_drop]; simp
    have len : (advance s j).payload.length=(advance s j).digit.w := by
      rw [State.payload,encode_length]
      exact (DivLoop.trajectory (advance s j).digit.job.init _).1
    have width := (numerical_digit (advance s j).digit).2.2
    simp only [advance]
    by_cases em : (advance s j).fuel.isEmpty
    · rw [State.next,if_pos em]
      have ef : (advance s j).fuel=[] := List.isEmpty_iff.mp em
      rw [←f,ef] at dr
      exact ⟨w,c,ef.trans dr.symm,a.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ j)) _)⟩
    · rw [State.next,if_neg em]
      refine ⟨w,width.trans c,?_ ,?_⟩
      · rw [dr,←f]
      · change ((advance s j).acc++pair (advance s j).payload []).length≤_
        rw [List.length_append,plen,len,w]
        simp only [List.length_nil,Nat.add_zero]
        calc
          _ ≤ (s.acc.length+j*(2*s.digit.w+1))+(2*s.digit.w+1) :=
            Nat.add_le_add_right a _
          _ = _ := by
            rw [Nat.succ_mul j (2*s.digit.w+1),Nat.add_assoc]

theorem radix_iterations :
    Computes State.file (fun s=>(advance s (s.fuel.length+1)).file) := by
  apply computes_trajectory (fun s : State=>s.fuel.length+1) (fun s j=>(advance s j).file)
    (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=2)
  · intro s
    rw [advance,size_formula]
    have h : s.fuel.length+1≤8*s.digit.w+2*s.digit.current.length+2*s.fuel.length+s.acc.length+10+1 := by omega
    nlinarith
  · intro s j hj
    rw [advance,size_formula,size_formula]
    obtain ⟨w,c,f,a⟩ := trajectory s j
    rw [w,c,f]
    have hf : (s.fuel.drop j).length≤s.fuel.length := by simp
    let L := 8*s.digit.w+2*s.digit.current.length+2*s.fuel.length+s.acc.length+10+1
    have h1 : j≤L := by dsimp [L]; omega
    have h2 : 2*s.digit.w+1≤L := by dsimp [L]; omega
    have hb : j*(2*s.digit.w+1)≤L*L := Nat.mul_le_mul h1 h2
    dsimp [L] at hb
    nlinarith
  · apply (radix_step.reindex (fun s : Σ s : State,Fin (s.fuel.length+1)=>advance s.1 s.2.val)).congr
    intro s
    change (advance s.1 s.2.val).fuel.isEmpty :: _ = _
    have eq : (advance s.1 s.2.val).fuel.isEmpty=decide (s.2.val+1=s.1.fuel.length+1) := by
      rw [(trajectory _ _).2.2.1]
      have ht := s.2.isLt
      cases e:s.1.fuel.drop s.2.val with
      | nil =>
        have l := congrArg List.length e
        simp [List.length_drop] at l
        simp [show s.2.val=s.1.fuel.length by omega]
      | cons b bs =>
        have l := congrArg List.length e
        simp [List.length_drop] at l
        simp [show s.2.val≠s.1.fuel.length by omega]
    rw [eq]
    rfl

#print axioms radix_step
#print axioms radix_iterations
end SharpETH.GeneralSender.Radix
