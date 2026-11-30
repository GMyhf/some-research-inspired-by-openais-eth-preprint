import Paper7.OrdinaryMenuOracleHost
import Paper7.OrdinaryMenuOraclePrefix
import Paper7.NativeDfsFileCallSpace

/-! Run the real ordinary caller inside both nested tables while
retaining the high-language oracle. Every join stops at an actual
caller configuration in the shared named tapes. -/
namespace Paper7.OrdinaryMenuPublic.OracleHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized
open NativeDfsControl NativeDfsControl.Exchange Scratch.Map
open OracleHeader Sequential
variable (D:ReductionLanguages.Decider) (o:Fin D.k) (A:Relativized.Word→Bool)
abbrev Core:=Config 19 (size_ D.k) 2
abbrev Saved₁:=Fin (q₁ D o)→Bool
abbrev Saved₂:=Fin 7→Bool
abbrev Saved₃:=Fin 11→Bool
def pad₁ (a:Saved₁ D o) (C:Core D):=leftState a C
def pad₂ (b:Saved₂) (C:Config (19+q₁ D o+1) (size_ D.k) 2):=leftState b C
def pad₃ (c:Saved₃) (C:Config (19+q₁ D o+1+7+1) (size_ D.k) 2):=leftState c C
theorem local₁ (elapsed n:ℕ) (b:Saved₂) (c:Saved₃) (from_ to_:Config (19+q₁ D o+1) (size_ D.k) 2)
    (known:run (plain D o) from_ n=to_):
    ∃t≤n,(device D o).execute A elapsed (pad₃ D o c (pad₂ D o b from_)) t=pad₃ D o c (pad₂ D o b to_):=by
  obtain ⟨u,hu,eq₁⟩:=Subroutine.prefix_run (second D o) (plain D o) (Controller.host D.k) b from_ n
  obtain ⟨t,ht,eq₂⟩:=Returning.prefix_run (last_ D o) (caller D o) (header D o)
    (leftRef (leftRef (bit accept))) (callee D.k) A elapsed u c (pad₂ D o b from_)
  exact ⟨t,ht.trans hu,eq₂.trans (congrArg (leftState c) (eq₁.trans (congrArg (leftState b) known)))⟩
theorem primary_run (elapsed n:ℕ) (a:Saved₁ D o) (b:Saved₂) (c:Saved₃) (X Y:Core D)
    (known:run (primary D.k) X n=Y):
    ∃t≤n,(device D o).execute A elapsed (pad₃ D o c (pad₂ D o b (pad₁ D o a X))) t=
      pad₃ D o c (pad₂ D o b (pad₁ D o a Y)):=by
  obtain ⟨u,hu,eq₁⟩:=Subroutine.prefix_run (first D o) (primary D.k) (binary D o).machine a X n
  obtain ⟨t,ht,eq₂⟩:=local₁ D o A elapsed u b c _ _ (eq₁.trans (congrArg (leftState a) known))
  exact ⟨t,ht.trans hu,eq₂⟩
theorem inspect (elapsed:ℕ) (a:Saved₁ D o) (b:Saved₂) (c:Saved₃) (i j l:Bool) (w:Bits):
    let x:=record (i::j::l::w)
    ∃t≤10,(device D o).execute A elapsed (site D o a b c 0 blank x []) t=
      site D o a b c (operation (i,j,l)) (i,j,l) x []:=
  primary_run D o A elapsed 10 a b c _ _ (checked D.k i j l w [])
def callMode (local_:Bool):Phase:=if local_ then localCall else queryCall
def handoff (local_:Bool):Phase:=if local_ then exchangeCall else submitCall
theorem progressed (elapsed:ℕ) (a:Saved₁ D o) (b:Saved₂) (c:Saved₃)
    (loc:Bool) (v:Flags) (x y:Bits) (t W:ℕ)
    (call_:FileCall.Returns D o (Fields.word x) (Fields.word y) t W):
    ∃u≤28*(x.length+y.length+t+1)+2,∃a':Saved₁ D o,
      (device D o).execute A elapsed (site D o a b c (callMode loc) v (record x) []) u=
        site D o a' b c (handoff loc) blank (record x) (record y):=by
  let p:=callMode loc
  let Z:=start_ D.k p v (record x) []
  let G:=binary D o
  let I:=first D o
  have transferred:Subroutine.enter I Z=G.initial (Fields.word (record x)):=by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,heads D.k p v (record x) [],?_⟩
    funext i z h
    change Z.tape i z h=_
    rw [show Z.tape=filePair (record x) [] from tapes ..,Controller.uploaded]
    exact (source_cells G (Fields.word (record x)) i z h).symm
  obtain ⟨n,fee,stop_,homes,media,_,_⟩:=FixedOrigin.ordinary D o x y t W
    ⟨call_.1,call_.2.1,call_.2.2.1⟩ call_.2.2.2
  let end_:=run G.machine (G.initial (Fields.word (record x))) n
  have call: I.calling Z.register=true:=by
    change (Z.register (bit localCall)||Z.register (bit queryCall))=true
    rw [show Z.register=pose p v from register ..,mode,mode]
    cases loc <;> simp [p,callMode,localCall,queryCall]
  have stopZ:(primary D.k).table[code (read Z)]=none:=
    stop D.k _ _ _ _ (by cases loc <;> decide)
  have ended:G.machine.table[code (read (run G.machine (Subroutine.enter I Z) n))]=none:=by
    rw [transferred];exact stop_
  obtain ⟨u,hu,eq₁⟩:=Subroutine.invocation I (primary D.k) G.machine a Z n stopZ call ended
  rw [transferred] at eq₁
  have ret:Subroutine.leave I Z.register end_=start_ D.k (handoff loc) blank (record x) (record y):=by
    apply ReductionLanguages.config_ext
    · change pose (if Z.register (bit localCall) then exchangeCall else submitCall) blank=
        (start_ D.k (handoff loc) blank (record x) (record y)).register
      rw [show Z.register=pose p v from register ..,mode,register]
      cases loc <;> rfl
    · exact homes.trans (heads ..).symm
    · let back:=Controller.backed D o (record x) (record y) (fun _=>false) end_ homes media
      exact ((congrArg Config.tape back).trans (large_tape D.k Exchange.stamp _ _)).trans (tapes ..).symm
  have eq₂:run (plain D o) (pad₁ D o a Z) u=
      pad₁ D o end_.register (start_ D.k (handoff loc) blank (record x) (record y)):=
    eq₁.trans (congrArg (leftState end_.register) ret)
  obtain ⟨s,hs,arrive⟩:=local₁ D o A elapsed u b c _ _ eq₂
  exact ⟨s,by omega,end_.register,arrive⟩
end Paper7.OrdinaryMenuPublic.OracleHost
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.inspect
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.progressed
