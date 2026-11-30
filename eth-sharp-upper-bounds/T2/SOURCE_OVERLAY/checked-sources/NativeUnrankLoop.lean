import NativeUnrankStep
import UnrankTrajectory
import CanonicalLoop
import Paper7.NativeDfsPolynomialFiles

/-! One ordinary variable-length loop over one compact block. Pascal
rows are the supplied polynomial table, not an oracle for the outcome. -/
noncomputable section
namespace SharpETH.Compact.NativeUnrankLoop
open Paper7 NativeDfsControl.Files NativeBinary FinitePrecision
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open UnrankTrajectory SharpUpper.Canonical.Loop

structure Job where
  N : Nat
  need : Nat
  initial : FinitePrecision.Word (N+1)
  hn : need≤N

def Job.blank (j : Job) : Cell := ⟨j.need,j.initial.val,[]⟩
def Job.at_ (j : Job) (i : Nat) := run j.N j.blank i
def Job.fit (j : Job) (i : Nat) : (j.at_ i).rank<2^(j.N+1) :=
  (run_bounded ..).2.1.trans_lt j.initial.val_lt
def Job.num (j : Job) (i : Nat) : FinitePrecision.Word (j.N+1) := ((j.at_ i).rank : Nat)

theorem rank_val (j : Job) (i : Nat) : (j.num i).val=(j.at_ i).rank := by
  unfold Job.num
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (j.fit i)]

def Job.step (j : Job) (i : Nat) : NativeUnrankStep.Job :=
  ⟨j.N,j.N-(i+1),(j.at_ i).need,j.num i,Nat.sub_le ..,
    (run_bounded ..).1.trans j.hn⟩

def Job.state (j : Job) (i : Nat) : List Bool :=
  pair (tally (j.N+1)) (pair (PascalFrame.bank j.N) (pair (tally i)
    (pair (tally (j.at_ i).need) (pair (encode (j.N+1) (j.num i)) (j.at_ i).bits))))

abbrev Site := Σ j : Job, Fin (j.N+1)
def Site.src (q : Site) : List Bool := false::q.1.state q.2.val
def Site.stamp (q : Site) := decide (q.2.val+1=q.1.N+1)

theorem correct_step (j : Job) (i : Nat) (h : i<j.N) :
    let S := j.step i
    (j.at_ (i+1)).need = S.need-S.take.toNat ∧
    (j.at_ (i+1)).rank = S.residual.val ∧
    (j.at_ (i+1)).bits = (j.at_ i).bits++[S.take] := by
  dsimp only
  have c : (j.step i).cutoff.val = cutoff (j.N-(i+1)) (j.at_ i).need :=
    NativeUnrankStep.exact_cutoff _
  have rv : (j.step i).r.val=(j.at_ i).rank := rank_val j i
  have take_ : (j.step i).take = decide ((j.at_ i).rank < cutoff (j.N-(i+1)) (j.at_ i).need) := by
    unfold NativeUnrankStep.Job.take
    rw [rv,c]
  have next_ : j.at_ (i+1) = next (j.N-(i+1)) (j.at_ i) := by
    unfold Job.at_
    rw [UnrankTrajectory.run,if_pos h]
  rw [next_,NativeUnrankStep.residual_nat,take_,rv,c]
  simp only [next]
  by_cases b : (j.at_ i).rank < cutoff (j.N-(i+1)) (j.at_ i).need <;>
    simp [b,Job.step]

theorem callback :
    Prints Site.src (fun q => q.stamp::q.1.state (q.2.val+1)) := by
  let s := dropOne (fun _ : Site=>false) (fun q=>q.1.state q.2.val)
  let n := s.first
  let bank := s.second.first
  let index := s.second.second.first
  let count := s.second.second.second.first
  let rank := s.second.second.second.second.first
  let bits := s.second.second.second.second.second
  have i : Prints Site.src (fun q=>tally q.2.val) := index
  have N : Prints Site.src (fun q=>tally (q.1.N+1)) := n
  let dims : Site→Fin 2→Nat := fun q=>![q.1.N+1,q.2.val]
  have args (k : Fin 2) : Prints Site.src (fun q=>tally (dims q k)) := by
    fin_cases k
    · exact N
    · exact i
  have tail : Prints Site.src (fun q=>tally (q.1.N-q.2.val)) := by
    apply (term Site.src (by decide:2≤252) dims args
      (((Term.var 0).minus (.var 1)).minus (.constant 1))).congr
    intro q
    simp only [dims,Term.eval,Term.minus,Bin.eval]
    congr 1
    simp
    omega
  have a : Prints Site.src (fun q=>tally (q.1.N-(q.2.val+1))) := by
    apply (term Site.src (by decide:2≤252) dims args
      (((Term.var 0).minus (.var 1)).minus (.constant 2))).congr
    intro q
    simp only [dims,Term.eval,Term.minus,Bin.eval]
    congr 1
    simp
    omega
  let S := fun q : Site => q.1.step q.2.val
  have new := (n.both (bank.both (a.both (count.both rank)))).then_
    (NativeUnrankStep.printed.reindex S)
  let was := count.both (rank.both bits)
  let would := new.second.first.both (new.second.second.both (bits.append new.first))
  let field := tail.ifEmpty was would
  have flag : Prints Site.src (fun q=>[q.stamp]) := by
    apply (tail.ifEmpty (constant Site.src [true]) (constant Site.src [false])).congr
    intro q
    have qbound := q.2.isLt
    have eq : q.1.N-q.2.val=0 ↔ q.2.val+1=q.1.N+1 := by omega
    simp only [tally,List.length_replicate,Site.stamp,eq]
    split <;> simp_all
  apply (flag.append (n.both (bank.both (i.successor.both field)))).congr
  intro q
  change q.stamp::pair (tally (q.1.N+1)) (pair (PascalFrame.bank q.1.N)
    (pair (tally (q.2.val+1)) (if (tally (q.1.N-q.2.val)).length=0 then _ else _))) = _
  simp only [tally,List.length_replicate]
  by_cases h : q.2.val < q.1.N
  · rw [if_neg (by omega)]
    obtain ⟨need, val, bits⟩ := correct_step q.1 q.2.val h
    have word : q.1.num (q.2.val+1) = (S q).residual := by
      apply ZMod.val_injective
      exact (rank_val ..).trans val
    unfold Job.state
    simp only [tally,need,word,bits]
    rfl
  · rw [if_pos (by omega)]
    have same : q.1.at_ (q.2.val+1) = q.1.at_ q.2.val := by
      rw [Job.at_,run,if_neg h]; rfl
    have word : q.1.num (q.2.val+1) = q.1.num q.2.val := by simp [Job.num,same]
    unfold Job.state
    simp only [tally,same,word]

theorem state_extent (j : Job) (i : Nat) :
    (j.state i).length = 4*(j.N+1)+2*(PascalFrame.bank j.N).length+2*i+
      2*(j.at_ i).need+(j.at_ i).bits.length+5 := by
  simp only [Job.state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,encode_length]
  omega

theorem measured_from_state :
    Computes (fun j : Job=>j.state 0) (fun j=>j.state (j.N+1)) := by
  apply computes_trajectory (fun j : Job=>j.N+1) Job.state (fun _=>Nat.zero_lt_succ _)
    (B:=4) (e:=1)
  · intro j
    rw [pow_one,state_extent]
    omega
  · intro j i hi
    rw [pow_one,state_extent,state_extent]
    have dec := run_bounded j.N j.blank i
    change (j.at_ i).need≤j.need ∧ _ ∧ (j.at_ i).bits.length≤0+i at dec
    have init : (j.at_ 0).need=j.need := rfl
    rw [init]
    omega
  · exact callback.computes

def Job.source (j : Job) : List Bool :=
  pair (tally (j.N+1))
    (pair (PascalFrame.bank j.N) (pair (tally j.need) (encode (j.N+1) j.initial)))

theorem measured : Computes Job.source (fun j=>(j.at_ (j.N+1)).bits) := by
  let input := copy Job.source
  have init : Prints Job.source (fun j=>j.state 0) := by
    apply (input.first.both (input.second.first.both ((constant Job.source []).both
      (input.second.second.first.both (input.second.second.second.both
        (constant Job.source [])))))).congr
    intro j
    have h : j.num 0 = j.initial := by
      apply ZMod.val_injective
      rw [rank_val]
      rfl
    unfold Job.state
    rw [h]
    rfl
  have out : Prints (fun j : Job=>j.state (j.N+1)) (fun j=>(j.at_ (j.N+1)).bits) :=
    (copy (fun j : Job=>j.state (j.N+1))).second.second.second.second.second
  exact (init.computes.then_ measured_from_state).then_ out.computes

theorem exact_bits (j : Job) {w : ChoiceWord j.N j.need}
    (valid : ChoiceWord.unrank j.N j.need j.initial.val = some w) :
    (j.at_ (j.N+1)).bits=w.bits := by
  have h := ChoiceWord.rank_of_unrank valid
  change (run j.N ⟨j.need,j.initial.val,[]⟩ (j.N+1)).bits = _
  rw [←h,final_extra]

theorem guard : Prints Job.source (fun j=>[decide (j.initial.val<j.N.choose j.need)]) := by
  let src := copy Job.source
  have N : Prints Job.source (fun j=>tally (j.N+1)) := src.first
  have n : Prints Job.source (fun j : Job=>tally j.N) :=
    N.then_ (predecessor (fun j : Job=>j.N))
  have v := PascalFrame.physical_lookup N n src.second.second.first src.second.first
    (fun _=>le_rfl) Job.hn
  let ar : Job→NativeRankGuards.Job := fun j=>⟨j.N+1,j.initial,PascalFrame.digit _ j.N j.need⟩
  have req : Prints Job.source (fun j=>(ar j).src) := N.both (src.second.second.second.both v)
  apply (req.then_ (NativeRankGuards.less_printed.reindex ar)).congr
  intro j
  change [decide (j.initial.val < (PascalFrame.digit j.N j.N j.need).val)] = _
  rw [PascalFrame.digit_val _ _ _ le_rfl]

def Job.answer (j : Job) : List Bool :=
  match ChoiceWord.unrank j.N j.need j.initial.val with
  | some w => true::w.bits
  | none => [false]

theorem decoded : Computes Job.source Job.answer := by
  let g := guard.then_ (substitute (fun j : Job=>[decide (j.initial.val<j.N.choose j.need)])
    (fun b=>if b then [] else [false]))
  let yes := (constant Job.source [true]).computes.append measured
  let no := constant Job.source [false]
  let choose := if_empty_file
    (fun j : Job => [decide (j.initial.val<j.N.choose j.need)].flatMap
      (fun b=>if b then [] else [false]))
    (fun j=>true::(j.at_ (j.N+1)).bits) (fun _=>[false])
  apply ((g.computes.both (yes.both no.computes)).then_ choose.computes).congr
  intro j
  rcases h : ChoiceWord.unrank j.N j.need j.initial.val with _ | w
  · have bad := (ChoiceWord.unrank_none_iff _ _ _).mp h
    simp [Job.answer,h,not_lt.mpr bad]
  · have good := (ChoiceWord.rank_of_unrank h) ▸ w.rank_lt
    simp [Job.answer,h,good,exact_bits j h]

#print axioms guard
#print axioms decoded
#print axioms measured_from_state
#print axioms measured
#print axioms exact_bits
#print axioms correct_step
#print axioms callback
end SharpETH.Compact.NativeUnrankLoop
