import PascalFrame
import NativeRankGuards

/-! Exactly one charged unranking step using the supplied compact
binary Pascal bank. The residual rank always occupies the same width.
Only slot/need counters have unary encodings. -/
noncomputable section
namespace SharpETH.Compact.NativeUnrankStep
open Paper7 NativeDfsControl.Files
open NativeBinary FinitePrecision
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Job where
  N : Nat
  a : Nat
  need : Nat
  r : FinitePrecision.Word (N+1)
  ha : a ≤ N
  hn : need ≤ N

def Job.source (j : Job) : List Bool :=
  pair (tally (j.N+1)) (pair (PascalFrame.bank j.N) (
    pair (tally j.a) (pair (tally j.need) (encode (j.N+1) j.r))))

def Job.cutoff (j : Job) : FinitePrecision.Word (j.N+1) :=
  if j.need = 0 then 0 else PascalFrame.digit j.N j.a (j.need-1)

def Job.arith (j : Job) : NativeRankGuards.Job := ⟨j.N+1,j.r,j.cutoff⟩
def Job.take (j : Job) : Bool := decide (j.r.val < j.cutoff.val)
def Job.residual (j : Job) : FinitePrecision.Word (j.N+1) :=
  if j.take then j.r else j.r-j.cutoff

def Job.out (j : Job) : List Bool :=
  pair [j.take] (pair (tally (j.need - j.take.toNat)) (encode (j.N+1) j.residual))

theorem step_prepare : Prints Job.source (fun j : Job=>j.arith.src) := by
  let pre := copy Job.source
  have p : Prints Job.source (fun j => tally (j.N+1)) := pre.first
  have bank : Prints Job.source (fun j => PascalFrame.bank j.N) := pre.second.first
  have a : Prints Job.source (fun j => tally j.a) := pre.second.second.first
  have need : Prints Job.source (fun j => tally j.need) := pre.second.second.second.first
  have r : Prints Job.source (fun j => encode (j.N+1) j.r) := pre.second.second.second.second
  let val : Job→Fin 1→Nat := fun j _=>j.need
  have params (i : Fin 1) : Prints Job.source (fun j : Job=>tally (val j i)) := need
  have pred : Prints Job.source (fun j : Job=>tally (j.need-1)) :=
    term Job.source (by decide : 1≤252) val params ((Term.var 0).minus (.constant 1))
  have measured := PascalFrame.physical_lookup p a pred bank Job.ha
    (fun j => (Nat.sub_le ..).trans j.hn)
  have zero : Prints Job.source (fun j : Job=>encode (j.N+1) (0 : FinitePrecision.Word (j.N+1))) := by
    have q := p.then_ (substitute (fun j : Job=>tally (j.N+1)) (fun _=>[false]))
    apply q.congr
    intro j
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate,
      show (0 : FinitePrecision.Word (j.N+1))=(0 : Nat) by simp,encode_cast,low_zero]
  apply (p.both (r.both (need.ifEmpty zero measured))).congr
  intro j
  simp only [tally,List.length_replicate,Job.arith,NativeRankGuards.Job.src,Job.cutoff]
  split <;> rfl

theorem printed : Prints Job.source Job.out := by
  have calc_ := step_prepare.then_ (NativeRankGuards.step_printed.reindex Job.arith)
  have exact_ : Prints Job.source (fun j : Job=>pair [j.take] (encode (j.N+1) j.residual)) := by
    apply calc_.congr
    intro j
    change j.arith.step = _
    simp only [Job.arith,NativeRankGuards.Job.step,NativeRankGuards.Job.less,
      NativeRankGuards.Job.sub,Job.take,Job.residual,decide_eq_true_eq]
    split <;> simp_all
  have mark := exact_.first.then_ (substitute (fun j : Job=>[j.take])
    (fun b=>if b then [true] else []))
  have bitAsTally : Prints Job.source (fun j : Job=>tally j.take.toNat) := by
    apply mark.congr
    intro j
    cases j.take <;> rfl
  have req (i : Fin 2) : Prints Job.source (fun j : Job=>tally ((![j.need,j.take.toNat] : Fin 2→Nat) i)) := by
    fin_cases i
    · exact (copy Job.source).second.second.second.first
    · exact bitAsTally
  have need : Prints Job.source (fun j : Job=>tally (j.need-j.take.toNat)) :=
    term Job.source (by decide : 2≤252) (fun j : Job=>![j.need,j.take.toNat])
      req ((Term.var 0).minus (.var 1))
  exact exact_.first.both (need.both exact_.second)

theorem exact_cutoff (j : Job) :
    j.cutoff.val = if j.need=0 then 0 else j.a.choose (j.need-1) := by
  unfold Job.cutoff
  split
  · simp
  · exact PascalFrame.digit_val _ _ _ j.ha

theorem residual_nat (j : Job) : j.residual.val = (if j.take then j.r.val else j.r.val-j.cutoff.val) := by
  unfold Job.residual
  split
  · rfl
  · have h : j.cutoff.val ≤ j.r.val := by
      simpa only [Job.take,decide_eq_true_eq,not_lt] using ‹¬ j.take = true›
    have same : j.r-j.cutoff = ((j.r.val-j.cutoff.val : Nat) : FinitePrecision.Word (j.N+1)) := by
      symm
      apply eq_sub_iff_add_eq.mpr
      calc
        _ = (((j.r.val-j.cutoff.val : Nat)+(j.cutoff.val : Nat) : Nat) :
              FinitePrecision.Word (j.N+1)) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
        _ = j.r := by rw [Nat.sub_add_cancel h,ZMod.natCast_zmod_val]
    rw [same,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt j.r.val_lt)]

#print axioms step_prepare
#print axioms printed
#print axioms exact_cutoff
#print axioms residual_nat
end SharpETH.Compact.NativeUnrankStep
