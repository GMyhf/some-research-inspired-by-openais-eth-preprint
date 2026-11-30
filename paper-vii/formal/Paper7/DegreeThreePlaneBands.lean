import Paper7.DegreeThreePlaneSweep
import Paper7.DegreeThreePlaneGeometry

/-! An adjacent exchange has a literal integer-coordinate strip
drawing: only its two exchanged centerlines meet, at the unique proper
midpoint. Consecutive strips can meet only on their common seam and at
the matching numbered row. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Bands
def toRow (r i:ℕ):ℕ:=if i=r then r+1 else if i=r+1 then r else i
def node (c i:ℕ):Point:=(8*(c:ℤ),8*(i:ℤ))
def start_ (c i:ℕ):Point:=node c i
def end_ (c r i:ℕ):Point:=node (c+1) (toRow r i)
def meets (c r i:ℕ) (p:RealPoint):Prop:=On (start_ c i) (end_ c r i) p
def pair_ (r i j:ℕ):Prop:=(i=r ∧ j=r+1) ∨ (j=r ∧ i=r+1)
def center (c r:ℕ):Point:=(8*(c:ℤ)+4,8*(r:ℤ)+4)
private theorem gap (r i j:ℕ) (diff:i<j) (no:¬pair_ r i j):max i (toRow r i)<min j (toRow r j):=by
  unfold toRow pair_ at *;split_ifs <;>omega
private theorem parameter (c r i:ℕ) (p:RealPoint) (on_:meets c r i p):
    ∃t:ℝ,0≤t ∧ t≤1 ∧ p.1=8*(c:ℝ)+8*t ∧ p.2=(1-t)*(8*(i:ℝ))+t*(8*(toRow r i:ℝ)):=by
  obtain ⟨t,lo,hi,x,y⟩:=on_
  refine ⟨t,lo,hi,?_,?_⟩
  · rw [x];simp [start_,end_,node];ring
  · simpa [start_,end_,node] using y
private theorem boxed_row (c r i:ℕ) (p:RealPoint) (on_:meets c r i p):
    8*((min i (toRow r i):ℕ):ℝ)≤p.2 ∧ p.2≤8*((max i (toRow r i):ℕ):ℝ):=by
  obtain ⟨_,_,v,u⟩:=on_box on_
  rcases le_total i (toRow r i) with le_|le_
  · have h:8*(i:ℤ)≤8*(toRow r i:ℤ):=by exact_mod_cast Nat.mul_le_mul_left 8 le_
    simpa [low,high,start_,end_,node,min_eq_left le_,max_eq_right le_,min_eq_left h,max_eq_right h] using And.intro v u
  · have h:8*(toRow r i:ℤ)≤8*(i:ℤ):=by exact_mod_cast Nat.mul_le_mul_left 8 le_
    simpa [low,high,start_,end_,node,min_eq_right le_,max_eq_left le_,min_eq_right h,max_eq_left h] using And.intro v u
private theorem midpoint (c r:ℕ) (p:RealPoint) (a:meets c r r p) (b:meets c r (r+1) p):p=real (center c r):=by
  obtain ⟨t,_,_,xt,yt⟩:=parameter c r r p a
  obtain ⟨s,_,_,xs,ys⟩:=parameter c r (r+1) p b
  have eq:t=s:=by linarith
  subst s
  rw [show toRow r r=r+1 by simp [toRow]] at yt
  rw [show toRow r (r+1)=r by simp [toRow]] at ys
  push_cast at yt ys
  apply Prod.ext
  · change p.1=((8*(c:ℤ)+4:ℤ):ℝ);push_cast;nlinarith
  · change p.2=((8*(r:ℤ)+4:ℤ):ℝ);push_cast;nlinarith

theorem exact (c r i j:ℕ) (different:i≠j) (p:RealPoint) (a:meets c r i p) (b:meets c r j p):
    pair_ r i j ∧ p=real (center c r):=by
  by_cases h:pair_ r i j
  · refine ⟨h,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact midpoint _ _ _ a b
    · exact midpoint _ _ _ b a
  · have disjoint {i j:ℕ} (lt_:i<j) (none:¬pair_ r i j) (a:meets c r i p) (b:meets c r j p):False:=by
      have g:=gap r i j lt_ none
      have x:(max i (toRow r i):ℝ)<min (j:ℝ) (toRow r j):=by exact_mod_cast g
      have lo:=(boxed_row c r i p a).2;have hi:=(boxed_row c r j p b).1
      push_cast at lo hi
      linarith
    rcases lt_or_gt_of_ne different with lt_|lt_
    · exact (disjoint lt_ h a b).elim
    · exact (disjoint lt_ (fun h'=>h (Or.symm h')) b a).elim

theorem cross_here (c r:ℕ):meets c r r (real (center c r)) ∧ meets c r (r+1) (real (center c r)):=by
  constructor <;>refine ⟨(1/2:ℝ),by norm_num,by norm_num,?_,?_⟩ <;>
    simp [real,center,start_,end_,node,toRow] <;>ring

theorem seam (c d r s i j:ℕ) (lt_:c<d) (p:RealPoint) (a:meets c r i p) (b:meets d s j p):
    d=c+1 ∧ j=toRow r i ∧ p=real (node d j):=by
  obtain ⟨t,lt₁,lt₂,xt,yt⟩:=parameter c r i p a
  obtain ⟨u,lu₁,lu₂,xu,yu⟩:=parameter d s j p b
  have dl:(c:ℝ)+1≤d:=by exact_mod_cast lt_
  have dr:(d:ℝ)=c+1:=by linarith
  have den:d=c+1:=by exact_mod_cast dr
  have t1:t=1:=by linarith
  have u0:u=0:=by linarith
  rw [t1] at yt
  rw [u0] at yu xu
  simp only [sub_self,zero_mul,one_mul,zero_add,sub_zero,mul_zero,add_zero] at yt yu xu
  refine ⟨den,?_,?_⟩
  · exact_mod_cast (show (j:ℝ)=toRow r i by linarith)
  · apply Prod.ext <;>simp only [real,node,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] <;>assumption
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Bands
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Bands.exact
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Bands.seam
