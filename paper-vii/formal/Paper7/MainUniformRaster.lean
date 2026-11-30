import Paper7.MainUniformStream
import Paper7.NativeDfsFileSplit
import Paper7.NativeDfsLeafMaskFile
import Paper7.NativeDfsComparedFields

/-! Packed rows on an ordinary file with a binary row address and a
small moving offset. The total number of rows is never a unary input. -/
noncomputable section
namespace Paper7.UniformStream.Raster
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (mask)

def count (w h:ℕ):=2^w*(h+1)
def row (h z:ℕ):=z/(h+1)
def col (h z:ℕ):=z%(h+1)
def sample (words_:α→ℕ→Files.Word) (h:α→ℕ) (p:α) (z:ℕ):Bool:=
  ((words_ p (row (h p) z))[col (h p) z]?).getD false
def request (s:α→Files.Word) (w:α→ℕ) (p:α) (i:ℕ):=pair (s p) (mask (w p) i)
def state (s:α→Files.Word) (w h:α→ℕ) (p:α) (z:ℕ):=pair (request s w p (row (h p) z)) (tally (col (h p) z))

theorem row_lt {z w h:ℕ} (live:z<count w h):row h z<2^w:= (Nat.div_lt_iff_lt_mul (Nat.succ_pos h)).mpr live
theorem col_le (h z:ℕ):col h z≤h:=Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem step (h z:ℕ):
    (if col h z=h then (row h z+1,0) else (row h z,col h z+1))=(row h (z+1),col h (z+1)):=by
  let d:=h+1;let q:=row h z;let c:=col h z
  have dpos:0<d:=Nat.succ_pos _
  have hv:c+q*d=z:=by simpa only [q,c,d,row,col,Nat.mul_comm (z/(h+1))] using Nat.mod_add_div z (h+1)
  by_cases edge:col h z=h
  · have end_:z+1=(q+1)*d:=by rw [Nat.succ_mul];dsimp only [c] at hv;rw [edge] at hv;dsimp only [d] at *;omega
    rw [if_pos edge,end_];simp only [row,col,Nat.mul_div_cancel _ dpos,Nat.mul_mod_left,q,d]
  · have gap:c+1<d:=by have:=col_le h z;dsimp only [c,d];omega
    have next_:z+1=(c+1)+d*q:=by rw [Nat.mul_comm d q];omega
    rw [if_neg edge,next_]
    change (q,c+1)=((c+1+d*q)/d,(c+1+d*q)%d)
    rw [Nat.add_mul_div_left _ _ dpos,Nat.div_eq_of_lt gap,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt gap]

theorem done_iff {w h z:ℕ} (live:z<count w h):
    z+1=count w h ↔ col h z=h ∧ row h z+1=2^w:=by
  have J:=step h z;have before:=row_lt live
  have final_:row h (count w h)=2^w:=Nat.mul_div_cancel _ (Nat.succ_pos _)
  constructor
  · intro end_;rw [end_,final_] at J
    split at J
    · exact ⟨by assumption,congrArg Prod.fst J⟩
    · have eq_:row h z=2^w:=congrArg Prod.fst J;omega
  · rintro ⟨col_,row_⟩
    have e:=Nat.mod_add_div z (h+1)
    change col h z+(h+1)*row h z=z at e
    rw [col_] at e
    rw [count,←row_,Nat.succ_mul];nlinarith only [e]

theorem read_bit {α:Type} (s:α→Files.Word) (k:α→ℕ) (word:α→Files.Word)
    (pos:Prints s (fun i=>tally (k i))) (data_:Prints s word) (valid:∀i,k i<(word i).length):
    Prints s (fun i=>[((word i)[k i]?).getD false]):=by
  let left:=fun i=>(word i).take (k i)
  let right:=fun i=>(word i).drop (k i)
  have both:Prints s (fun i=>left i++right i):=data_.congr (fun i=>(List.take_append_drop ..).symm)
  have split_:=splitAt_ left right (fun i=>tally (k i)) (by
    intro i;simp only [tally,List.length_replicate,left,List.length_take,Nat.min_eq_left (valid i).le])
  let b:=fun i=>((word i)[k i]?).getD false
  let tail:=fun i=>(word i).drop (k i+1)
  have rem:Prints s (fun i=>b i::tail i):=((pos.both both).then_ split_).second.congr (by
    intro i;simp only [right,b,tail,List.getElem?_eq_getElem (valid i),Option.getD_some]
    exact (List.getElem_cons_drop (valid i)).symm)
  exact rem.then_ (NativeDfsLeaf.MaskFile.takeBit b tail)

end Paper7.UniformStream.Raster
#print axioms Paper7.UniformStream.Raster.done_iff
#print axioms Paper7.UniformStream.Raster.read_bit
