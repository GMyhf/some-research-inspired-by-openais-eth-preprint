import Paper7.NativeDfsFileOperations
/-! Separate a real byte string at a measured unary length.
Neither the split point nor the two resulting contents are auxiliary
inputs to the ordinary printer. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

theorem splitAt_ {α:Type u} (x y size:α→Word) (same:∀i,(size i).length=(x i).length):
    Prints (fun i=>pair (size i) (x i++y i)) (fun i=>pair (x i) (y i)):=by
  let w:=(first source).size;let a:=(second source).take w;let b:=(second source).drop w
  apply primitive _ _ (tagged source (pairParts a b));intro i
  let xs:=pair (size i) (x i++y i);let n:=xs.length
  have h:=pair_within (original xs) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (pairParts a b)
  obtain ⟨p,q⟩:=h.2.2.split w (h.2.1.length_.trans (same i))
  exact h.1.trans (printed_pair _ _ _ (memory xs) n _ _ p q)

theorem Prints.tallyAdd {α:Type u} {s:α→Word} {x y:α→ℕ}
    (p:Prints s (fun i=>tally (x i))) (q:Prints s (fun i=>tally (y i))):Prints s (fun i=>tally (x i+y i)):=
  (p.append q).congr (fun _=>(List.replicate_add ..).symm)

theorem Prints.tallyTimes {α:Type u} {s:α→Word} {x:α→ℕ}
    (p:Prints s (fun i=>tally (x i))) (n:ℕ):Prints s (fun i=>tally (n*x i)):=by
  induction n with
  | zero=>simpa only [Nat.zero_mul] using constant s []
  | succ n ih=>simpa only [Nat.succ_mul] using ih.tallyAdd p
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.splitAt_
