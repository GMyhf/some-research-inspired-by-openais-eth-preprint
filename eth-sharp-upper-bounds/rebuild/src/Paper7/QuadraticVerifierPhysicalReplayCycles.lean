import Paper7.QuadraticVerifierPhysicalReplayRows

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

def source (rs : List Row):ℤ→Sym:=Streaming.sym empty (text rs)

theorem source_loaded (rs : List Row):Printer.Loaded (source rs) 0 (text rs):=by
  intro i;simp [source,Streaming.sym,i.isLt]

theorem live_at (rs : List Row) (j : ℕ) (hi:j<(text rs).length):source rs j≠empty:=by
  have live:empty∉text rs:=StreamCode.file_live _ (by simpa only [records,List.flatMap_nil,List.append_nil] using live_records rs [])
  have cell:source rs j=(text rs)[j]:=by simp [source,Streaming.sym,hi]
  intro h;rw [←h,cell] at live;exact live (List.getElem_mem ..)

theorem eof (rs : List Row):source rs (text rs).length=empty:=by simp [source,Streaming.sym]
theorem before (rs : List Row):source rs (-1)=empty:=by simp [source,Streaming.sym]

theorem rewinding (rs : List Row) (n : ℕ) (a b : Bool) (m : ℤ→Bool) (small:n≤(text rs).length):
    Travel (source rs) (at_ .done ((n:ℤ)-1) 0 a b m) (at_ .head 0 0 false false m) (n+1):=by
  induction n with
  | zero=>
    have tick:=one (source rs) (at_ .done (-1) 0 a b m) ⟨home,2,1,none⟩ (by
      change rule _ (source rs (-1)) _ _=_;rw [before];rfl)
    simpa only [at_,after,home,modify,show displacement 2=1 from rfl,show displacement 1=0 from rfl,
      Nat.cast_zero,zero_sub,neg_add_cancel,add_zero] using tick
  | succ n ih=>
    have nonblank:=live_at rs n (by omega)
    have one_:=walks (source rs) .done .done n 0 a b m 0 1 (by simp [rule,nonblank])
    have gl:((n+1:ℕ):ℤ)-1=n:=by push_cast;omega
    have path:=trans one_ (ih (by omega))
    simpa only [gl,show displacement 0=(-1) from rfl,show displacement 1=0 from rfl,add_zero,Nat.add_comm 1 (n+1),sub_eq_add_neg] using path

theorem rewind (rs : List Row) (a b : Bool) (m : ℤ→Bool) (again:m 0=false):
    Travel (source rs) (at_ .head (text rs).length 0 a b m) (at_ .head 0 0 false false m) ((text rs).length+2):=by
  have first:=walks (source rs) .head .done (text rs).length 0 a b m 0 1 (by rw [eof];simp [rule,empty,again])
  have tail:=rewinding rs (text rs).length a b m le_rfl
  have path:=trans first tail
  simpa only [show displacement 0=(-1) from rfl,show displacement 1=0 from rfl,add_zero,sub_eq_add_neg,
    show 1+((text rs).length+1)=(text rs).length+2 by omega] using path

theorem finished (rs : List Row) (a b : Bool) (m : ℤ→Bool) (end_:m 0=true):
    hardware.table.get (code (read (frame (source rs) (at_ .head (text rs).length 0 a b m))))=none:=by
  apply halt;change rule _ (source rs (text rs).length) (m 0) _=none;rw [eof,end_];rfl

def start (m : ℤ→Bool):Image:=at_ .head 0 0 false false m
def cycleCost (rs : List Row):=ticks rs+((text rs).length+2)

theorem returned (rs : List Row) (m : ℤ→Bool) (more:(rows 0 m rs) 0=false):
    Travel (source rs) (start m) (start (rows 0 m rs)) (cycleCost rs):=by
  obtain ⟨a,b,path⟩:=pass (source rs) rs 0 false false m (source_loaded rs)
  simp only [zero_add] at path;exact trans path (rewind rs a b _ more)

def iterateRows (rs : List Row) (m : ℤ→Bool):ℕ→ℤ→Bool
  | 0=>m
  | n+1=>rows 0 (iterateRows rs m n) rs

theorem repeated (rs : List Row) (m : ℤ→Bool) (n : ℕ) (again:∀j<n,iterateRows rs m (j+1) 0=false):
    Travel (source rs) (start m) (start (iterateRows rs m n)) (n*cycleCost rs):=by
  induction n with
  | zero=>simp only [Nat.zero_mul,iterateRows,Travel,run]
  | succ n ih=>
    rw [Nat.succ_mul]
    exact trans (ih (fun j h=>again j (by omega))) (returned rs _ (again n (by omega)))

theorem last_pass (rs : List Row) (m : ℤ→Bool) (p : ℕ) (more:∀j<p,iterateRows rs m (j+1) 0=false) (stop:iterateRows rs m (p+1) 0=true):
    ∃a b,Travel (source rs) (start m) (at_ .head (text rs).length 0 a b (iterateRows rs m (p+1))) (p*cycleCost rs+ticks rs) ∧
      hardware.table.get (code (read (frame (source rs) (at_ .head (text rs).length 0 a b (iterateRows rs m (p+1))))))=none:=by
  obtain ⟨a,b,pass_⟩:=pass (source rs) rs 0 false false (iterateRows rs m p) (source_loaded rs)
  simp only [zero_add] at pass_
  exact ⟨a,b,trans (repeated rs m p more) pass_,finished rs a b _ stop⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.last_pass

