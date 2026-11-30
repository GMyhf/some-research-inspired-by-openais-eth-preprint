import Paper7.WilliamsTableauAddress

/-! For a deterministic machine, all locally valid witnesses record the same
control, heads, symbols and cells. The pointwise existential union of the
valid witnesses is consequently a single valid witness, including when the
unused fields and the redundant branch bits have many legal completions. -/
noncomputable section
namespace Paper7.WilliamsIKW.History
open WilliamsHierarchy WilliamsTableau WordSimulation.MultiTape ReductionLanguages
variable {D : Decider}
abbrev program (D : Decider) := Program.deterministic D
def fixed (D : Decider) (x : Input) (t : ℕ) :=
  trace (program D) x (fun _ => false) t
theorem step (C : Config D.q D.k 2) (a b : Bool) :
    (program D).advance C a = (program D).advance C b := by
  unfold Program.advance program
  rw [Program.deterministic_select, Program.deterministic_select]
theorem state {H : WilliamsTableau.History (program D) d T} (ok : Valid x H) (t : Fin (T+1)) :
    (H t).agrees T (fixed D x t.val) := by
  induction t using Fin.induction with
  | zero => exact ((H 0).start_iff T x).mp ok.1
  | succ t ih =>
    have go := ((H t.castSucc).step_iff (H t.succ) T (fixed D x t.val) ih (ok.2.1 _)).mp (ok.2.2.1 t)
    change (H t.succ).agrees T (trace (program D) x _ (t.val+1))
    rw [trace_succ, step _ false (H t.castSucc).pick]
    exact go

structure Same {p : Program} (r s : Row p d) : Prop where
  reg : r.reg = s.reg
  head : r.head = s.head
  tape : r.tape = s.tape
  seen : r.seen = s.seen

theorem same {H K : WilliamsTableau.History (program D) d T} (a : Valid x H) (b : Valid x K)
    (t : Fin (T+1)) : Same (H t) (K t) := by
  obtain ⟨ac, ah, aw⟩ := state a t
  obtain ⟨bc, bh, bw⟩ := state b t
  have hh (i) : (H t).head i = (K t).head i := pos_inj T ((ah i).trans (bh i).symm)
  have ww (i z j) : (H t).tape i z j = (K t).tape i z j := (aw i z j).trans (bw i z j).symm
  refine ⟨ac.trans bc.symm, funext hh, funext (fun i => funext (fun z => funext (ww i z))), ?_⟩
  funext i j
  exact (a.2.1 t _ i rfl j).trans ((ww _ _ _).trans (by rw [hh i]; exact (b.2.1 t _ i rfl j).symm))

theorem transfer {H K : WilliamsTableau.History (program D) d T} (a : Valid x H)
    (eq_ : ∀t, Same (K t) (H t)) : Valid x K := by
  have st (t) : (K t).agrees T (fixed D x t.val) := by
    obtain ⟨reg, head, tape, _⟩ := eq_ t
    simpa only [Row.agrees, reg, head, tape] using state a t
  have reads (t z) : (K t).reads z := by
    obtain ⟨_, head, tape, seen⟩ := eq_ t
    simpa only [Row.reads, head, tape, seen] using a.2.1 t z
  refine ⟨((K 0).start_iff T x).mpr (st 0), reads, ?_, ?_⟩
  · intro t
    apply ((K t.castSucc).step_iff (K t.succ) T (fixed D x t.val) (st _) (reads _)).mpr
    have go := st t.succ
    change (K t.succ).agrees T (trace (program D) x _ (t.val+1)) at go
    rwa [trace_succ, step _ false (K t.castSucc).pick] at go
  · exact ((K (Fin.last T)).end_iff T (fixed D x T) (st _) (reads _)).mpr
      (((H (Fin.last T)).end_iff T (fixed D x T) (state a _) (a.2.1 _)).mp a.2.2.2)

open Classical in
def union (p : Program) (x : Input) (fit : T < 2^h) : Wire p h d :=
  fun y => decide (∃w : Wire p h d, Valid x (decodeTable fit w) ∧ w y = true)

theorem union_bit {p : Program} {w : Wire p h d} {fit : T < 2^h}
    (a : Valid x (decodeTable fit w)) (y : Fin (addrWidth p h d) → Bool)
    (unique : ∀v : Wire p h d, Valid x (decodeTable fit v) → v y = w y) :
    union p x fit y = w y := by
  classical
  apply Bool.eq_iff_iff.mpr
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨v, h, b⟩ => (unique v h).symm.trans b, fun h => ⟨w, a, h⟩⟩

attribute [local irreducible] union

theorem union_valid {fit : T < 2^h} {w : Wire (program D) h d}
    (a : Valid x (decodeTable fit w)) : Valid x (decodeTable fit (union (program D) x fit : Wire (program D) h d)) := by
  apply transfer a
  intro t
  let p := program D
  let u : Wire p h d := union p x fit
  let tm := instant fit t
  have agree (z : Cell d) (l : Lane p)
      (f : ∀v : Wire p h d, Valid x (decodeTable fit v) → sample v tm z l = sample w tm z l) :
      sample u tm z l = sample w tm z l := union_bit a _ f
  change Same (decodeRow u tm) (decodeRow w tm)
  have compared (v : Wire p h d) (ok : Valid x (decodeTable fit v)) : Same (decodeRow v tm) (decodeRow w tm) :=
    same (D:=D) (H:=decodeTable fit v) (K:=decodeTable fit w) ok a t
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    change sample u tm (positive0 d) (regL p i) = sample w tm (positive0 d) (regL p i)
    exact agree (positive0 d) (regL p i) (fun v valid => congrFun (compared v valid).reg i)
  · funext i
    apply Fin.ext
    change FiniteThreshold.number (fun j : Fin d => sample u tm (ordinalBit j) (headL p i)) =
      FiniteThreshold.number (fun j : Fin d => sample w tm (ordinalBit j) (headL p i))
    apply congrArg FiniteThreshold.number
    funext j
    apply agree (ordinalBit j) (headL p i)
    intro v valid
    let a1 := fun k : Fin d => sample v tm (ordinalBit k) (headL p i)
    let a2 := fun k : Fin d => sample w tm (ordinalBit k) (headL p i)
    have codes : FiniteThreshold.number a1 = FiniteThreshold.number a2 := congrArg Fin.val (congrFun (compared v valid).head i)
    exact congrFun (FiniteThreshold.number_injective d codes) j
  · funext i z j
    change sample u tm z (dataL p i j) = sample w tm z (dataL p i j)
    exact agree z (dataL p i j) (fun v valid => congrFun (congrFun (congrFun (compared v valid).tape i) z) j)
  · funext i j
    change sample u tm (positive0 d) (readL p i j) = sample w tm (positive0 d) (readL p i j)
    exact agree (positive0 d) (readL p i j) (fun v valid => congrFun (congrFun (compared v valid).seen i) j)

end Paper7.WilliamsIKW.History
#print axioms Paper7.WilliamsIKW.History.union_valid
