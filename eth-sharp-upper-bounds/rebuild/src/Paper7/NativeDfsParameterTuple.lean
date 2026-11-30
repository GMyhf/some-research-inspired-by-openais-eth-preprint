import Paper7.NativeDfsFileOperations
/-! A fixed number of measured unary source parameters can be saved
in a standard self-delimiting tuple. Both printing and retrieving each
field execute from the caller's source word. -/
namespace Paper7.NativeDfsControl.Files

def tuple:{k:ℕ}→(Fin k→ℕ)→Word
  | 0, _ =>[]
  | k+1, f =>pair (tally (f 0)) (tuple (k:=k) (f∘Fin.succ))

theorem tuple_field {α:Type u} (v:α→Fin k→ℕ) (j:Fin k):Prints (fun i=>tuple (v i)) (fun i=>tally (v i j)):=by
  induction k with
  | zero=>exact j.elim0
  | succ k ih=>
    refine Fin.cases ?_ (fun j=>?_) j
    · exact (copy (fun i=>tuple (v i))).first
    · let vs:=fun i=>v i∘Fin.succ
      exact (copy (fun i=>tuple (v i))).second.then_ (ih vs j)

theorem tuple_written {α:Type u} (s:α→Word) (v:α→Fin k→ℕ) (args:∀j,Prints s (fun i=>tally (v i j))):Prints s (fun i=>tuple (v i)):=by
  induction k with
  | zero=>exact constant s []
  | succ k ih=>exact (args 0).both (ih (fun i=>v i∘Fin.succ) (fun j=>args j.succ))
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.tuple_field
#print axioms Paper7.NativeDfsControl.Files.tuple_written
