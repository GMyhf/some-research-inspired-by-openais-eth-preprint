import Paper7.QuantumFairPhysicalMedia
import Paper7.NativeDfsFileCallSpace

/-! The complete ordinary callback really runs between two consecutive
feedback states. Time uses the actual callback duration and the file
sweep; the space estimate instead uses the callback's own space. -/
namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Preparation.Scratch.Map
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
def control (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (p:Exchange.Mode):Fin (Controller.device D o).q→Bool:=
  Sequential.registers false (pc p) c
def fair (D:Decider) (o:Fin D.k):Machine (Mode (Controller.device D o).q) (size_ D.k) 2:=
  cycling (table D o) (slot D.k 0) (control D o (fun _=>false) issue)
def ready (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (h:Bool) (x:List Bool) (off:ℕ):=
  placed (slot D.k 0) (.inl (control D o c (verdict h))) 0 (filePair (Controller.source h x) []) off
theorem resident (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (h:Bool) (x:List Bool) (off:ℕ):
    embed Hook (Sequential.leftState c (stage D.k (verdict h) (Controller.source h x) [])) off=ready D o c h x off:=by
  unfold embed ready placed Sequential.leftState
  congr 1
  · change (large D.k _).head=_;rw [large_head];funext i;simp
  · exact large_tape ..
def stays (M:Machine Q k B) (bits:ℕ→Bool) (C:State Q k B) (t w:ℕ):Prop:=
  ∀j≤t,∀i,-(w:ℤ)≤(trace M bits C j).head i ∧ (trace M bits C j).head i≤(w:ℤ)
theorem callback (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (off:ℕ) (bits:ℕ→Bool)
    (x y:List Bool) (h:Bool) (t W:ℕ)
    (ok:FileCall.Returns D o (Fields.word (false::x)) (Fields.word (h::y)) t W):
    ∃v≤fee x y t,∃d,stays (fair D o) bits (ready D o c false x off) v (room x y W) ∧
      trace (fair D o) bits (ready D o c false x off) v=ready D o d h y off:=by
  obtain ⟨u,fee_,d,within,arrive⟩:=round_ D o c x y h t W ⟨ok.1,ok.2.1,ok.2.2.1⟩ ok.2.2.2
  obtain ⟨v,le_,hit,steps⟩:=approach (table D o) (leave (slot D.k 0)) (hook (slot D.k 0) (control D o (fun _=>false) issue)) _ _ u off bits arrive
  refine ⟨v,le_.trans fee_,d,?_,?_⟩
  · intro j hj i
    have eq_:=steps j hj
    rw [←resident D o c false x off]
    change _≤(trace _ _ _ j).head i ∧ (trace _ _ _ j).head i≤_
    have headEq:(trace (fair D o) bits (embed Hook (Sequential.leftState c (stage D.k issue (Controller.source false x) [])) off) j).head i=
      (run (table D o) (Sequential.leftState c (stage D.k issue (Controller.source false x) [])) j).head i:=
        congrArg (fun s=>s.head i) eq_
    change _≤(trace (fair D o) bits (embed Hook (Sequential.leftState c (stage D.k issue (Controller.source false x) [])) off) j).head i ∧
      (trace (fair D o) bits (embed Hook (Sequential.leftState c (stage D.k issue (Controller.source false x) [])) off) j).head i≤_
    rw [headEq];exact within j (hj.trans le_) i
  · rw [←resident D o c false x off,←resident D o d h y off];exact hit
theorem stop_table (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (x:List Bool):
    (table D o).table[code (Sum.elim (control D o c (verdict true)) (fun i:Fin (size_ D.k)×Fin 2=>filePair x [] i.1 0 i.2))]=none:=by
  have stopped:=Subroutine.caller_stopped (wiring D o) (host D.k) (FixedOrigin.binary D o).machine c (stage D.k (verdict true) x [])
    (placed_stop D.k true x []) (by rfl)
  have same:read (Sequential.leftState c (stage D.k (verdict true) x []))=
      Sum.elim (control D o c (verdict true)) (fun i:Fin (size_ D.k)×Fin 2=>filePair x [] i.1 0 i.2):=by
    funext j;cases j with
    | inl j=>rfl
    | inr j=>change (large D.k _).tape j.1 ((large D.k _).head j.1) j.2=_;rw [large_tape,large_head];rfl
  rw [same] at stopped;exact stopped
theorem one_coin (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (x:List Bool) (off:ℕ) (bits:ℕ→Bool):
    trace (fair D o) bits (ready D o c true (false::x) off) 6=ready D o (fun _=>false) false (bits off::x) (off+1):=by
  let f:=Controller.source true (false::x)
  have h:=resumed (table D o) (slot D.k 0) (control D o (fun _=>false) issue) (control D o c (verdict true))
    (filePair f []) off bits (stop_table D o c f) (second_status D.k true false x)
  rw [patched] at h;exact h
theorem last_ (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool) (x:List Bool) (off:ℕ) (bits:ℕ→Bool):
    trace (fair D o) bits (ready D o c true (true::x) off) 6=
      placed (slot D.k 0) (.inr (.done_):Mode (Controller.device D o).q) 0 (filePair (Controller.source true (true::x)) []) off:=
  ended (table D o) (slot D.k 0) _ (control D o c (verdict true)) _ off bits (stop_table D o c _) (second_status D.k true true x)
#print axioms callback
#print axioms one_coin
end Paper7.QuantumFairPhysical
