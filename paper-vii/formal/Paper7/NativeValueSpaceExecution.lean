import Paper7.NativeValueSpaceQueryLaw
import Paper7.NativeValueSpaceInitial

/-! The same ordinary file machine simulates every step of a fixed
relativized machine, including reading the actual query port and running
the polynomial-space answer machine. The public clock and the work
window appear as real files. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages MainUniform Numbers NormalBarrier
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1150000
variable {α:Type} (M:Relativized.Machine q k) (A:Files.Word→Bool) (s:α→Files.Word) (T:α→ℕ)
def radius (a:α):ℕ:=(s a).length+T a+2
def win (a:α) (j:ℕ):Window q k:=pack (radius s T a) (actual M A (Fields.word (s a)) j)
def state (a:α) (j:ℕ):Files.Word:=Files.pair (tally (T a)) (Files.pair (tally j) (win M A s T a j).file)
abbrev Visit:=(a:α)×Fin (T a)
def stepRaw:=TraceClock.from_ T (state M A s T)
def stepped:=TraceClock.into T (state M A s T)
theorem radius_file (clock:Prints s (fun a=>tally (T a))):Prints s (fun a=>tally (radius s T a)):=
  Capped.totalize (plus (plus (copy s).length_.computes clock.computes) (const s 2))
theorem step_file (underlying:SpaceFile.Runs id (fun x=>[A x])):SpaceFile.Runs (stepRaw M A s T) (stepped M A s T):=by
  let src:=stepRaw M A s T
  let j:=fun p:Visit T=>p.2.val
  let room:=fun p:Visit T=>show j p+1≤radius s T p.1 by have:=p.2.isLt;dsimp [j,radius];omega
  let w:=fun p:Visit T=>win M A s T p.1 (j p)
  let tim:=fun p:Visit T=>(⟨w p,j p,Nat.le_of_succ_le (room p)⟩:Timed q k)
  let query:=fun p:Visit T=>(tim p).word M.port
  let b:=fun p:Visit T=>A (query p)
  have old:Prints src (fun p:Visit T=>state M A s T p.1 (j p)):=dropOne (fun _=>false) _
  have ask:Prints src query:=old.second.then_ ((word_file M.port).reindex tim)
  have yes:SpaceFile.Runs src (fun p=>[b p]):=SpaceFile.then_ (SpaceFile.ordinary ask) (SpaceFile.reindex underlying query)
  let saved:=fun p:Visit T=>Files.pair [b p] (src p)
  have back:=((copy saved).second.then_ old)
  have command:=((copy saved).first.both back.second.second).then_ ((rebuilt M).reindex (fun p:Visit T=>(b p,w p)))
  have transitioned:Prints saved (fun p:Visit T=>(win M A s T p.1 (j p+1)).file):=by
    apply command.congr;intro p
    exact congrArg Window.file (step_ok M A (Fields.word (s p.1)) (radius s T p.1) (j p) (room p))
  have idx:Prints saved (fun p:Visit T=>tally (j p+1)):=back.second.first.successor
  have flag:=Capped.totalize (equals idx.computes back.first.computes)
  exact SpaceFile.around (copy src) yes (flag.append (back.first.both (idx.both transitioned)))

theorem simulated (clock:Prints s (fun a=>tally (T a))) (pos:∀a,0<T a)
    (underlying:SpaceFile.Runs id (fun x=>[A x])):SpaceFile.Runs s (fun a=>(win M A s T a (T a)).file):=by
  let R:=radius s T
  have initial_:=initial_file M s R (radius_file s T clock) (fun a=>show (s a).length≤(s a).length+T a+2 by omega)
  have started:Prints s (fun a=>state M A s T a 0):=clock.both ((constant s []).both initial_)
  obtain ⟨H,h,size_⟩:=clock.size_bound
  let L:=fun n=>H*(n+1)^h
  let rad:=fun n=>n+L n+2
  have poly:PolyBound (fun n=>2*L n+2*L n+(2*rad n+2*q+k*(2*(10*rad n+5)+1)+2)+2):=by
    unfold rad L
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,e,bill⟩:=poly
  have bounds(a:α) (j:ℕ) (lim:j≤T a):(state M A s T a j).length≤B*((s a).length+1)^e:=by
    apply le_trans _ (bill (s a).length)
    have t:T a≤L (s a).length:=by simpa only [tally,List.length_replicate] using size_ a
    have r:radius s T a≤rad (s a).length:=by dsimp [rad,radius];omega
    have sizes:=file_bound (win M A s T a j)
    change _≤2*radius s T a+2*q+k*(2*(10*radius s T a+5)+1)+2 at sizes
    simp only [state,Product.pair_size,tally,List.length_replicate]
    have fb:2*radius s T a+2*q+k*(2*(10*radius s T a+5)+1)+2≤
        2*rad (s a).length+2*q+k*(2*(10*rad (s a).length+5)+1)+2:=by gcongr
    omega
  exact SpaceFile.iterate s _ T (state M A s T) pos B e bounds started (copy _).second.second (step_file M A s T underlying)

end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.step_file
#print axioms Paper7.NativeValueOracle.SpaceWindow.simulated
