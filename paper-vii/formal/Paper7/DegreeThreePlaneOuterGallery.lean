import Paper7.DegreeThreePlaneMeshBox

/-! Counted rectangular galleries retain the exact location of every
piece. A directed segment of the assembled mesh is literally a
directed segment of one of the translated cells. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
namespace Layout
variable {I J:Type}
def segment (A:Layout I) (u v:Point):Prop:=∃i,A.s i=u ∧ A.d i=v

theorem joined {A:Layout I} {B:Layout J} {q:Axis} {k:ℤ} (lo:Below A q k) (hi:Above B q k) (u v:Point):
    (join A B q k lo hi).segment u v↔A.segment u v ∨ B.segment u v:=by
  constructor
  · rintro ⟨i,h⟩;cases i with
    | inl i=>exact .inl ⟨i,h⟩
    | inr i=>exact .inr ⟨i,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩);exact ⟨.inl i,h⟩;exact ⟨.inr i,h⟩

theorem translated (A:Layout I) (p u v:Point):
    (A.shift p).segment u v↔∃x y,A.segment x y ∧ u=move p x ∧ v=move p y:=by
  constructor
  · rintro ⟨i,e,f⟩;exact ⟨A.s i,A.d i,⟨i,rfl,rfl⟩,e.symm,f.symm⟩
  · rintro ⟨x,y,⟨i,rfl,rfl⟩,rfl,rfl⟩;exact ⟨i,rfl,rfl⟩
end Layout
namespace Box
variable {w h a b:ℕ}
def reframe (P:Box w h) (ew:w=a) (eh:h=b):Box a b:=
  ⟨P.Id,P.mesh,P.left_,ew ▸ P.right_,P.bottom,eh ▸ P.top⟩

theorem side_segments (P:Box w h) (Q:Box a h) (u v:Point):
    (P.side Q).mesh.segment u v ↔ P.mesh.segment u v ∨ ∃x y,Q.mesh.segment x y ∧ u=move (w,0) x ∧ v=move (w,0) y:=by
  unfold side;dsimp only;rw [Layout.joined,Layout.translated]

theorem stack_segments (P:Box w h) (Q:Box w a) (u v:Point):
    (P.stack Q).mesh.segment u v ↔ P.mesh.segment u v ∨ ∃x y,Q.mesh.segment x y ∧ u=move (0,h) x ∧ v=move (0,h) y:=by
  unfold stack;dsimp only;rw [Layout.joined,Layout.translated]

def rows {w h:ℕ}:(k:ℕ)→(Fin k→Box w h)→Box w (h*k)
  | 0,_=>empty _ _
  | k+1,f=>( (rows k (fun i=>f i.castSucc)).stack (f (Fin.last k))).reframe rfl (Nat.mul_succ _ _).symm

theorem row_segments {w h:ℕ} (k:ℕ) (f:Fin k→Box w h) (u v:Point):
    (rows k f).mesh.segment u v ↔ ∃(i:Fin k) (x y:Point),(f i).mesh.segment x y ∧
      u=move (0,((h*i.val:ℕ):ℤ)) x ∧ v=move (0,((h*i.val:ℕ):ℤ)) y:=by
  induction k with
  | zero=>constructor;rintro ⟨i,_⟩;exact i.elim;rintro ⟨i,_⟩;exact i.elim0
  | succ k ih=>
    change ((rows k (fun i=>f i.castSucc)).stack (f (Fin.last k))).mesh.segment u v↔_
    rw [stack_segments,ih]
    constructor
    · rintro (⟨i,x,y,m,hu,hv⟩|⟨x,y,m,hu,hv⟩)
      · exact ⟨i.castSucc,x,y,m,hu,hv⟩
      · exact ⟨Fin.last k,x,y,m,hu,hv⟩
    · rintro ⟨i,x,y,m,hu,hv⟩
      cases i using Fin.lastCases with
      | last=>exact .inr ⟨x,y,m,hu,hv⟩
      | cast i=>exact .inl ⟨i,x,y,m,hu,hv⟩

def columns {w h:ℕ}:(k:ℕ)→(Fin k→Box w h)→Box (w*k) h
  | 0,_=>empty _ _
  | k+1,f=>((columns k (fun i=>f i.castSucc)).side (f (Fin.last k))).reframe (Nat.mul_succ _ _).symm rfl

theorem column_segments {w h:ℕ} (k:ℕ) (f:Fin k→Box w h) (u v:Point):
    (columns k f).mesh.segment u v ↔ ∃(i:Fin k) (x y:Point),(f i).mesh.segment x y ∧
      u=move (((w*i.val:ℕ):ℤ),0) x ∧ v=move (((w*i.val:ℕ):ℤ),0) y:=by
  induction k with
  | zero=>constructor;rintro ⟨i,_⟩;exact i.elim;rintro ⟨i,_⟩;exact i.elim0
  | succ k ih=>
    change ((columns k (fun i=>f i.castSucc)).side (f (Fin.last k))).mesh.segment u v↔_
    rw [side_segments,ih]
    constructor
    · rintro (⟨i,x,y,m,hu,hv⟩|⟨x,y,m,hu,hv⟩)
      · exact ⟨i.castSucc,x,y,m,hu,hv⟩
      · exact ⟨Fin.last k,x,y,m,hu,hv⟩
    · rintro ⟨i,x,y,m,hu,hv⟩
      cases i using Fin.lastCases with
      | last=>exact .inr ⟨x,y,m,hu,hv⟩
      | cast i=>exact .inl ⟨i,x,y,m,hu,hv⟩
end Box
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Box.row_segments
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Box.column_segments
