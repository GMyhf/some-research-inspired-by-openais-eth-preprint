import Paper7.NormalBarrierSparseWalshCITapeHeaderProgram
import Paper7.NormalBarrierSparseWalshCITapeByteSegments

/-! The header transducer consumes every actual length and source bit
before it emits the parameter record. Only the short source and its
computed header contribute to the local width. -/
namespace Paper7.NormalBarrier.SparseWalshCI.HeaderScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
def budget (n h:ℕ):=3*n+h+10
theorem label_size (s:Phase):(label s).length=2:=by cases s <;>rfl
theorem code_size (s:State):(code s).length=2*s.rem+s.data_.length+6:=by
  simp only [code,NativeDfsLeaf.Product.pair_size,label_size,tally,List.length_replicate];omega
theorem small (n h:ℕ) (s:State) (r:s.rem≤n) (d:s.data_.length≤n):(code s).length≤budget n h:=by rw [code_size];dsimp only [budget];omega
theorem byte (F:Word→Word) (n h:ℕ) (s t:State) (b:Bool) (out:Word) (st:step s b=t) (give:write F s b=out)
    (sr:s.rem≤n) (sd:s.data_.length≤n) (tr:t.rem≤n) (td:t.data_.length≤n) (size:out.length≤budget n h):
    Segments.Runs (prog F) (budget n h) s t [b] out := by
  have eq_: (prog F).next_ s b=t:=st
  have ww: (prog F).emit s b=out:=give
  rw [←eq_,←ww]
  exact Segments.one (small n h s sr sd) (by change 1≤budget n h;dsimp [budget];omega)
    (ww ▸ size) (eq_ ▸ small n h t tr td)

theorem counted (F:Word→Word) (n h u j:ℕ) (range:u+j≤n):
    Segments.Runs (prog F) (budget n h) (counter u) (counter (u+j)) (tally j) [] := by
  induction j generalizing u with
  | zero=>exact Segments.nil_ _ _ _ (small n h _ (by change u≤n;omega) (Nat.zero_le _))
  | succ j ih=>
    have first:=byte F n h (counter u) (counter (u+1)) true [] rfl rfl (by change u≤n;omega)
      (Nat.zero_le _) (by change u+1≤n;omega) (Nat.zero_le _) (Nat.zero_le _)
    have tail:=ih (u+1) (by omega)
    have same:u+1+j=u+(j+1):=by omega
    rw [same] at tail
    exact Segments.append first tail

theorem saving (F:Word→Word) (raw pre:Word) (b:Bool) (xs:Word) (whole:pre++b::xs=raw):
    let header:=Scratch.Map.record (F raw)
    Segments.Runs (prog F) (budget raw.length header.length)
      (take_ (b::xs).length pre) gap (b::xs) header := by
  let h:= (Scratch.Map.record (F raw)).length
  have length_:pre.length+xs.length+1=raw.length:=by rw [←whole,List.length_append,List.length_cons];omega
  induction xs generalizing pre b with
  | nil=>
    apply byte F raw.length h (take_ 1 pre) gap b (Scratch.Map.record (F raw)) rfl
    · change Scratch.Map.record (F (pre++[b]))=_;rw [whole]
    · change 1≤raw.length;omega
    · change pre.length≤raw.length;omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change h≤budget raw.length h;dsimp [budget];omega
  | cons c xs ih=>
    let z:=pre++[b]
    have all_:z++c::xs=raw:=by simpa [z,List.append_assoc] using whole
    have old: (b::c::xs).length≤raw.length:=by rw [←whole,List.length_append];omega
    have room: (c::xs).length≤raw.length:=by simp only [List.length_cons] at old ⊢;omega
    have room':z.length+(c::xs).length=raw.length:=by simpa only [List.length_append] using congrArg List.length all_
    have eq_:step (take_ (b::c::xs).length pre) b=take_ (c::xs).length z:=by simp [step,take_,z]
    have silent:write F (take_ (b::c::xs).length pre) b=[]:=by simp [write,take_]
    have first:=byte F raw.length h _ _ b [] eq_ silent old (by change pre.length≤raw.length;omega)
      room (by change z.length≤raw.length;omega) (Nat.zero_le _)
    exact Segments.append first (ih z c all_ (by simp only [List.length_cons] at room';omega))

theorem header (F:Word→Word) (raw:Word):
    let out:=Scratch.Map.record (F raw)
    Segments.Runs (prog F) (budget raw.length out.length) (counter 0) gap (Fields.unary raw.length++raw) out := by
  let h:=(Scratch.Map.record (F raw)).length
  have init:=counted F raw.length h 0 raw.length (by omega)
  rw [Nat.zero_add] at init
  cases raw with
  | nil=>
    exact byte F 0 h (counter 0) gap false (Scratch.Map.record (F [])) rfl rfl (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by change h≤budget 0 h;dsimp [budget];omega)
  | cons b xs=>
    let n:=(b::xs).length
    have marker:=byte F n h (counter n) (take_ n []) false [] (by simp [step,counter,n]) (by simp [write,counter,n])
      (le_rfl) (Nat.zero_le _) le_rfl (Nat.zero_le _) (Nat.zero_le _)
    have save:=saving F (b::xs) [] b xs rfl
    have all_:=Segments.append init (Segments.append marker save)
    simpa only [Fields.unary,tally,List.append_assoc,List.singleton_append,List.nil_append,h,n] using all_

end Paper7.NormalBarrier.SparseWalshCI.HeaderScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.HeaderScan.header

