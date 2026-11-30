import Paper7.NativeValueSpaceSharpCount

/-! Concrete finite windows of a physically timed relativized
computation. Registers, every head position, both tracks of every tape,
and the transition selection all have fixed ordinary file operations. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 950000

theorem boolean {α:Type} {s:α→Files.Word} (n:ℕ) (x:α→Fin n→Bool)
    (read:∀i,Prints s (fun a=>[x a i])) (f:(Fin n→Bool)→Bool):Prints s (fun a=>[f (x a)]):=by
  exact CircuitRace.finite_choice s x (fun v _=>[f v]) read (fun v=>constant s [f v])

structure Window (q k:ℕ) where
  radius:ℕ
  registers:Fin q→Bool
  heads:Fin k→BoundedSpace.Pos radius
  tracks:Fin k→Fin 2→BoundedSpace.Pos radius→Bool

def posCount (w:Window q k):ℕ:=2*w.radius+1
def Window.bank (w:Window q k) (t:Fin k):Files.Word:=pair (tally (w.heads t).val)
  (pair (List.ofFn (w.tracks t 0)) (List.ofFn (w.tracks t 1)))
def Window.file (w:Window q k):Files.Word:=pair (tally w.radius) (pair (List.ofFn w.registers) (CircuitRace.words w.bank))
def Window.key (w:Window q k):Query q k 2→Bool:=Sum.elim w.registers (fun z=>w.tracks z.1 z.2 (w.heads z.1))
def chosen (M:Relativized.Machine q k) (b:Bool) (x:Query q k 2→Bool):Action q k 2:=
  match M.table[code x] with
  | .halt=>stationary x
  | .localOp a=>a
  | .ask zero one=>if b then one else zero

theorem cells:Numbers.N (Window.file (q:=q) (k:=k)) posCount:=
  plus (mul (const _ 2) (copy _).first.computes) (const _ 1)
theorem registers (i:Fin q):Prints (Window.file (q:=q) (k:=k)) (fun w=>[w.registers i]):=
  (copy _).second.first.then_ (CircuitRace.bit_read Window.registers i)
theorem bank (i:Fin k):Prints (Window.file (q:=q) (k:=k)) (fun w=>w.bank i):=
  (copy _).second.second.then_ (CircuitRace.words_read Window.bank i)
theorem track (i:Fin k) (j:Fin 2):Prints (Window.file (q:=q) (k:=k)) (fun w=>List.ofFn (w.tracks i j)):=by
  fin_cases j
  · exact (bank i).second.first
  · exact (bank i).second.second
theorem observed (p:Query q k 2):Prints (Window.file (q:=q) (k:=k)) (fun w=>[w.key p]):=by
  rcases p with i|⟨i,j⟩
  · exact registers i
  · exact ProbeRow.bitAt Window.file posCount (fun w=>w.tracks i j) (fun w=>w.heads i)
      (track i j) (bank i).first

abbrev Request (q k:ℕ):=Bool×Window q k
def req (r:Request q k):Files.Word:=pair [r.1] r.2.file
def action (M:Relativized.Machine q k) (r:Request q k):Action q k 2:=chosen M r.1 r.2.key

theorem output (M:Relativized.Machine q k) (f:Action q k 2→Bool):Prints req (fun r=>[f (action M r)]):=by
  let e:=queryCode q k 2
  let x:=fun (r:Request q k) (i:Fin (q+k*2))=>r.2.key (e.symm i)
  have each_ (i:Fin (q+k*2)):Prints req (fun r=>[x r i]):=(copy req).second.then_ ((observed (e.symm i)).reindex Prod.snd)
  have pick (b:Bool):Prints req (fun r:Request q k=>[f (chosen M b r.2.key)]):=by
    apply (boolean (q+k*2) x each_ (fun v=>f (chosen M b (v∘e)))).congr
    intro r;change [f (chosen M b (fun i=>r.2.key (e.symm (e i))))]=_
    simp only [Equiv.symm_apply_apply]
  apply (MaskFile.choose (copy req).first (pick true) (pick false)).congr
  intro r;rcases r with ⟨b,w⟩;cases b <;>rfl
end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.observed
#print axioms Paper7.NativeValueOracle.SpaceWindow.output
