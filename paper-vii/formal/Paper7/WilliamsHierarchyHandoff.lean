import Paper7.WilliamsHierarchyGuessPath
import Paper7.WilliamsHierarchyStream

/-! The reserved verifier tapes are blank after preprocessing and
remain blank during generation. Its input is the generator's real
rewound output tape, including after a sequence of zero guesses. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape Placement CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages.Preparation.CountCompiler.Sharp
structure Pipeline where
  P : Decider
  port : Fin P.k
  V : Decider
namespace Pipeline
def K (u:Pipeline):ℕ:=u.P.k+u.V.k
def pin (u:Pipeline):Fin u.K:=u.port.castAdd u.V.k
def seat (u:Pipeline):Layout 1 u.K where
  slot _:=u.pin
  lookup i:=if i=u.pin then some 0 else none
  lookup_slot i:=by simp [Fin.eq_zero i]
  slot_lookup i _ e:=by split at e <;>simp_all
def E (u:Pipeline):Decider:=extended u.P u.V.k
def copier (u:Pipeline):Device 2 u.K:=Device.place u.seat Guess.device
def judge (u:Pipeline):Device u.V.q u.K:=Device.fixed (machine (rightLayout u.port u.V.k) (Layout.refl 2) u.V.machine)
def inner (u:Pipeline):Device (2+u.V.q+1) u.K:=u.copier.sequential u.judge u.V.control
def innerStart (u:Pipeline):Fin (2+u.V.q+1)→Bool:=Sequential.registers false Guess.forward (fun _=>false)
def innerAccept (u:Pipeline):Fin (2+u.V.q+1):=Sequential.rightRef u.V.accept
def full (u:Pipeline):Device (u.P.q+(2+u.V.q+1)+1) u.K:=(Device.fixed u.E.machine).sequential u.inner u.innerStart
def initial (u:Pipeline):Fin (u.P.q+(2+u.V.q+1)+1)→Bool:=Sequential.registers false u.P.control (fun _=>false)
def accept (u:Pipeline):Fin (u.P.q+(2+u.V.q+1)+1):=Sequential.rightRef u.innerAccept
def combined (u:Pipeline):Program:=u.full.program u.initial u.accept
structure Ready (u:Pipeline) (C:Config q u.K 2) (w:Word):Prop where
  head : C.head u.pin=0
  written : ∀z h,C.tape u.pin z h=Relativized.RawWriter.sourceCell (Fields.word w) z h
  fresh : ∀j:Fin u.V.k,j.val≠0→C.head (Fin.natAdd u.P.k j)=0 ∧ ∀z h,C.tape (Fin.natAdd u.P.k j) z h=false
def changed (u:Pipeline) (r:Fin 2→Bool) (C:Config q u.K 2) (w:Word):Config 2 u.K 2:=
  ⟨r,fun j=>if j=u.pin then 0 else C.head j,fun j z b=>if j=u.pin then wordCell w z b else C.tape j z b⟩
theorem restore (u:Pipeline) (C:Config q u.K 2) (w:Word) (r:Fin 2→Bool) (ok:u.Ready C w):
    u.changed r C w=Sequential.transfer r C:=by
  apply config_ext
  · rfl
  · funext i;by_cases e:i=u.pin <;>simp [changed,Sequential.transfer,e,ok.head]
  · funext i z b;by_cases e:i=u.pin <;>simp [changed,Sequential.transfer,e,ok.written,canonical]
theorem updated (u:Pipeline) (C:Config q u.K 2) (w w':Word) (r r':Fin 2→Bool):
    fill u.seat (Layout.refl 2) (u.changed r C w) (Guess.view r' 0 w')=u.changed r' C w':=by
  apply config_ext
  · rfl
  · funext i;by_cases e:i=u.pin <;>simp [fill,seat,changed,e,Guess.view]
  · funext i z b;by_cases e:i=u.pin <;>simp [fill,seat,Layout.refl,changed,e,Guess.view]
theorem changed_ready (u:Pipeline) (C:Config q u.K 2) (w w':Word) (r:Fin 2→Bool) (ok:u.Ready C w):u.Ready (u.changed r C w') w':=by
  refine ⟨by simp [changed],by simp [changed,canonical],?_⟩;intro j ne
  have different:Fin.natAdd u.P.k j≠u.pin:=by intro e;have h:=congrArg Fin.val e;change u.P.k+j.val=u.port.val at h;have p:=u.port.isLt;omega
  simpa only [changed,if_neg different] using ok.fresh j ne
theorem received (u:Pipeline) (C:Config q u.K 2) (w:Word) (ok:u.Ready C w):
    restrict (rightLayout u.port u.V.k) (Layout.refl 2) (Sequential.transfer u.V.control C)=u.V.initial (Fields.word w):=by
  apply config_ext
  · rfl
  · funext i;change C.head (slot u.port i)=0;by_cases h:i.val=0
    · simpa only [slot,if_pos h] using ok.head
    · rw [slot,if_neg h];exact (ok.fresh i h).1
  · funext i z b;rw [source_cells];change C.tape (slot u.port i) z b=_;by_cases h:i.val=0
    · simpa only [slot,if_pos h] using ok.written z b
    · rw [slot,if_neg h,if_neg h];exact (ok.fresh i h).2 z b
theorem prepared (u:Pipeline) (x w:Word) (T W:ℕ) (h:FileCall.Returns u.P u.port (Fields.word x) (Fields.word w) T W):
    let C:=run u.E.machine (u.E.initial (Fields.word x)) T
    u.E.stopped C ∧ u.Ready C w:=by
  let C:=run u.E.machine (u.E.initial (Fields.word x)) T
  have saved:restrict (leftLayout u.P.k u.V.k) (Layout.refl 2) C=run u.P.machine (u.P.initial (Fields.word x)) T:=
    (Placement.run_exact ..).trans (congrArg (fun s=>run u.P.machine s T) (extended_start u.P u.V.k (Fields.word x)))
  refine ⟨(stopped_exact (leftLayout u.P.k u.V.k) _ _ C).mpr (by rw [saved];exact h.1),?_⟩
  refine ⟨(congrArg (fun s=>s.head u.port) saved).trans h.2.1,fun z b=>(congrArg (fun s=>s.tape u.port z b) saved).trans (h.2.2.1 z b),?_⟩
  intro j _;exact extra_blank u.P u.V.k (Fields.word x) T j ((Nat.zero_le _).trans_lt u.port.isLt)
end Pipeline
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Pipeline.prepared
#print axioms Paper7.WilliamsHierarchy.Pipeline.received
