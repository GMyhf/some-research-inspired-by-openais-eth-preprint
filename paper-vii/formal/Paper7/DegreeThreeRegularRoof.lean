import Paper7.DegreeThreePlaneGeometry
import Paper7.DegreeThreePlaneOuterAssignment

/-! All old integer vertices and all private bends lie on or below
one horizontal line. Distinct fan spokes from that line to the
point one row above it meet only at the new vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
open Mesh OuterSkeleton
open scoped Classical
def cap (h x:ℤ):Point:=(x,h+1)
def floor_ (h x:ℤ):Point:=(x,h)
theorem y (h:ℤ) (t:ℝ):(1-t)*(h:ℝ)+t*((h+1:ℤ):ℝ)=(h:ℝ)+t:=by push_cast;ring
theorem touch {h x z:ℤ} {p:RealPoint} (old:p.2≤(h:ℝ)) (line:On (floor_ h x) (cap h z) p):p=real (floor_ h x):=by
  obtain ⟨t,lo,_,hx,hy⟩:=line
  change p.2=(1-t)*(h:ℝ)+t*((h+1:ℤ):ℝ) at hy
  rw [y] at hy;have zero:t=0:=by linarith only [old,lo,hy]
  subst t;exact Prod.ext (by simpa [floor_,cap,real] using hx) (by simpa [floor_,real] using hy)
theorem meet {h a b z:ℤ} (different:a≠b) {p:RealPoint}
    (one:On (floor_ h a) (cap h z) p) (two:On (floor_ h b) (cap h z) p):p=real (cap h z):=by
  obtain ⟨t,_,_,ax,ay⟩:=one;obtain ⟨s,_,_,bx,by_⟩:=two
  change p.2=(1-t)*(h:ℝ)+t*((h+1:ℤ):ℝ) at ay
  change p.2=(1-s)*(h:ℝ)+s*((h+1:ℤ):ℝ) at by_
  rw [y] at ay by_
  have eq:s=t:=by linarith only [ay,by_]
  rw [eq] at bx
  change p.1=(1-t)*(a:ℝ)+t*(z:ℝ) at ax
  change p.1=(1-t)*(b:ℝ)+t*(z:ℝ) at bx
  have diff:(a:ℝ)≠b:=by exact_mod_cast different
  have zero:(1-t)*((a:ℝ)-(b:ℝ))=0:=by nlinarith only [ax,bx]
  have t1:t=1:=by rcases mul_eq_zero.mp zero with left|right;linarith only [left];exact (diff (sub_eq_zero.mp right)).elim
  rw [t1] at ax ay
  exact Prod.ext (by simpa [cap,real] using ax) (by simpa [cap,real] using ay)
def level (m:ℕ):ℤ:=100+(Strip.height m:ℤ)+80
def seat (j:Fin 3):ℤ:=400-50*(j.val:ℤ)
theorem seats:Function.Injective seat:=by decide
theorem ceiling {n m:ℕ} (T:ExactTable n m) (u:Atlas.Name T):(Atlas.position T u).2≤level m:=by
  unfold level Strip.height
  rcases u with (⟨i,v⟩|⟨cut,outer⟩)|(⟨c,v⟩|⟨cut,row,lane⟩)|(⟨c,v⟩|cut)|b|j
  · have q:=(Atlas.left_table.2 v).2.2.2;have f:=i.rev.isLt
    change 100+400*(i.rev.val:ℤ)+(Atlas.leftPt v).2≤_;omega
  · have f:=cut.isLt;change 100+400*(cut.val:ℤ)≤_;omega
  · have q:=(Atlas.mid_table.2 v).2.2.2;have f:=Atlas.room T c
    change 100+400*(Atlas.row T c:ℤ)+(Atlas.midPt v).2≤_;omega
  · have a:=row.isLt;have b:=lane.isLt
    change 100+400*(row.val:ℤ)+20+20*(lane.val:ℤ)≤_;omega
  · have q:=(Atlas.right_table.2 v).2.2.2;have a:=c.isLt
    change 100+1200*(c.val:ℤ)+(Atlas.rightPt v).2≤_;omega
  · have a:=cut.isLt;change 100+1200*(cut.val:ℤ)≤_;omega
  · change (20:ℤ)≤_;omega
  · exact le_rfl
theorem connector {n m:ℕ} (T:ExactTable n m) (live:T.Live) (j:Fin 3):
    Atlas.position T (Atlas.embedding T live (.base (Base.connector j)))=floor_ (level m) (seat j):=by
  fin_cases j <;>rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof.meet
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof.ceiling
