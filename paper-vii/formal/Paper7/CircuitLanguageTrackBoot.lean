import Paper7.CircuitLanguageTrackLoader
import Paper7.CircuitLanguageTrackResult

/-! On the true binary input the loader's final head positions and all
eight tracks coincide exactly with the fixed family printer's boot state.
No input-specific tape replacement occurs at the control transfer. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyDecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter RecordSource ReductionLanguages

def origin (P : Printer Sym 1):Fin (1+P.scratch+5):=0
theorem separate (P : Printer Sym 1) : slot P 3≠origin P:=by
  intro eq;have h:=congrArg Fin.val eq;change 1+P.scratch+3=0 at h;omega
def controller (P : Printer Sym 1):=(boot P (fun _=>0) (fun _=>false)).register
def source (P : Printer Sym 1) (x : Input):=TrackLoad.state (origin P) (slot P 3) .mark x 0 false 0
def dest (P : Printer Sym 1) (x : Input):=TrackLoad.state (origin P) (slot P 3) .done x x.1 false 0
def loader (P : Printer Sym 1):=TrackLoad.machine (origin P) (slot P 3)
def staged (P : Printer Sym 1):=Sequential.machine (loader P) (hardware P) (controller P)
def start (P : Printer Sym 1) (x : Input):=Sequential.leftState (controller P) (source P x)
def stageCtrl (P : Printer Sym 1):=Sequential.registers false (TrackLoad.glyph .mark) (controller P)
def hardwareAll (P : Printer Sym 1):=Sequential.machine (staged P) (Reader.machine (slot P 4)) Reader.entry
def base (P : Printer Sym 1) (x : Input):=Sequential.leftState Reader.entry (start P x)
def control (P : Printer Sym 1):=Sequential.registers false (stageCtrl P) Reader.entry

theorem raw_source (P : Printer Sym 1) (x : Input) : source P x=TrackPairs.raw (b:=4) (TrackLoad.glyph .mark) x:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;simp [TrackLoad.group]
  · funext i z h
    have first_ : i=origin P ↔ i.val=0:=Fin.ext_iff
    by_cases first:i.val=0
    · have here:=first_.mpr first
      simp only [TrackLoad.group,if_pos here,TrackLoad.start_source,first,and_true]
      by_cases finite:0≤z ∧ z.toNat<x.1
      · fin_cases h <;> simp [TrackLoad.orig,TrackLoad.valbit,finite]
      · have missing : ¬(0≤z ∧ z.toNat<x.1):=finite
        fin_cases h <;> simp [TrackLoad.orig,TrackLoad.valbit,missing]
    · have off:i≠origin P:=fun h=>first (first_.mp h)
      simp only [TrackLoad.group,if_neg off,first,and_false,dif_neg,not_false_eq_true]
      by_cases target:i=slot P 3 <;> simp [target,TrackLoad.empty_buffer]

theorem raw_base (P : Printer Sym 1) (x : Input) : base P x=TrackPairs.raw (b:=4) (control P) x:=by
  rw [base,start,raw_source];rfl

theorem loaded (P : Printer Sym 1) (x : Input) :
    Sequential.transfer (controller P) (dest P x)=boot P (fun _=>x.1) (TrackLoad.valbit x):=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · change (dest P x).head=(boot P (fun _=>x.1) (TrackLoad.valbit x)).head
    rw [seed_heads];funext i;simp [dest,TrackLoad.state,TrackLoad.group]
  · funext i z h
    change (dest P x).tape i z h=(boot P (fun _=>x.1) (TrackLoad.valbit x)).tape i z h
    rw [seed_cells]
    have first_ : i=origin P ↔ i.val=0:=Fin.ext_iff
    have target : i=slot P 3 ↔ i.val=1+P.scratch+3:=Fin.ext_iff
    by_cases src:i.val<1
    · have hit:=first_.mpr (by omega : i.val=0)
      simp only [dest,TrackLoad.state,TrackLoad.group,if_pos hit,dif_pos src,TrackLoad.clean_source]
    · have off : i≠origin P:=fun e=>src (by rw [first_.mp e];decide)
      simp only [dest,TrackLoad.state,TrackLoad.group,if_neg off,dif_neg src]
      by_cases dst:i=slot P 3
      · simp [dst,TrackLoad.full_buffer,slot,Physical.Producer.rear]
      · simp [dst,show i.val≠1+P.scratch+3 from fun e=>dst (target.mpr e)]

end Paper7.CircuitLanguages.Preparation.FamilyDecision
#print axioms Paper7.CircuitLanguages.Preparation.FamilyDecision.loaded


