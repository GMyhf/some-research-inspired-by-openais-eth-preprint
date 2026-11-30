import Paper7.DegreeThreePlaneOuterTables

/-! Coordinatewise order embeddings preserve the axis-aligned box
certificates. This permits an exterior sleeve to span any number of
900-unit switching columns. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer
variable {V E:Type} {G:Graph V E} {p:V→Point} {w h z:ℕ} {f:ℤ→ℤ}
def across (f:ℤ→ℤ) (a:Point):Point:=(f a.1,a.2)

private theorem low_x (mono:StrictMono f) (a b:Point):(low (across f a) (across f b)).1=f (low a b).1:=by
  exact mono.monotone.map_min.symm
private theorem high_x (mono:StrictMono f) (a b:Point):(high (across f a) (across f b)).1=f (high a b).1:=by
  exact mono.monotone.map_max.symm
private theorem fence_x (mono:StrictMono f) (a b c d n:ℤ):fence (f a) (f b) (f c) (f d) (f n)↔fence a b c d n:=by
  simp only [fence,mono.le_iff_le]
private theorem pin_x (mono:StrictMono f) (a b c d n:Point):pin (across f a) (across f b) (across f c) (across f d) (across f n)↔pin a b c d n:=by
  unfold pin;rw [low_x mono,low_x mono,high_x mono,high_x mono];exact and_congr (fence_x mono ..) Iff.rfl
private theorem apart_x (mono:StrictMono f) (a b c d:Point):apart (across f a) (across f b) (across f c) (across f d)↔apart a b c d:=by
  simp only [apart,low_x mono,high_x mono,mono.lt_iff_lt];rfl

def Chart.stretch (H:Chart G p w h) (mono:StrictMono f) (zero:f 0=0) (end_:f w=z):Chart G (across f∘p) z h:=by
  refine ⟨?_,H.distinct,?_,?_,?_,?_⟩
  · intro i j eq;apply H.injective
    have a:=congrArg (Prod.fst : Point→ℤ) eq;have b:=congrArg (Prod.snd : Point→ℤ) eq
    exact Prod.ext (mono.injective a) b
  · intro e v inside_;apply H.clear e v
    change boxed (across f _) (across f _) (across f _) at inside_
    unfold boxed at inside_;rw [low_x mono,high_x mono] at inside_
    exact ⟨mono.le_iff_le.mp inside_.1,mono.le_iff_le.mp inside_.2.1,inside_.2.2⟩
  · intro e d ne;unfold simpleGuard;dsimp only [Function.comp_apply]
    rw [apart_x mono,pin_x mono,pin_x mono];exact H.safe e d ne
  · intro i;have b:=H.boundary i
    exact ⟨zero ▸ mono.monotone b.1,end_ ▸ mono.monotone b.2.1,b.2.2⟩
  · intro i;obtain ⟨l,r,b,t⟩:=H.transverse i
    exact ⟨l.imp (fun e=>zero ▸ mono e) (fun e=>zero ▸ mono e),r.imp (fun e=>end_ ▸ mono e) (fun e=>end_ ▸ mono e),b,t⟩

def shiftPast (delta:ℕ) (x:ℤ):ℤ:=if x≤500 then x else x+delta
theorem shiftPast_mono (delta:ℕ):StrictMono (shiftPast delta):=by
  intro x y less;unfold shiftPast;split_ifs <;>omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Chart.stretch
