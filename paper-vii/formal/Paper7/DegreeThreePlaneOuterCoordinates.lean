import Paper7.DegreeThreePlaneOuterAtlas

/-! Coordinates distinguish all physical cell names, including adjacent
cells at a shared boundary. Row interiors use open integer intervals,
and exchange interiors lie strictly between two vertical seams. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh
variable {n m q:ℕ} (T:ExactTable n m)
theorem cancel (t:Point):Function.Injective (move t):=by
  intro x y h
  exact Prod.ext (Int.add_left_cancel (congrArg (Prod.fst : Point→ℤ) h)) (Int.add_left_cancel (congrArg (Prod.snd : Point→ℤ) h))

theorem left_injective:Function.Injective (@leftPos q):=by
  rintro (⟨i,v⟩|⟨i,outer⟩) (⟨j,u⟩|⟨j,outer'⟩) eq
  all_goals have y:=congrArg (Prod.snd : Point→ℤ) eq;dsimp only [leftPos,move] at y
  · have a:=(left_table.2 v).2.2;have b:=(left_table.2 u).2.2
    have idx:i.rev=j.rev:=Fin.ext (by omega)
    have same:i=j:=by simpa only [Fin.rev_rev] using congrArg Fin.rev idx
    subst j;exact congrArg (Left.cell i) (left_table.1 (cancel _ eq))
  · have a:=(left_table.2 v).2.2;omega
  · have b:=(left_table.2 u).2.2;omega
  · have ij:i=j:=Fin.ext (by omega);subst j
    have x:=congrArg (Prod.fst : Point→ℤ) eq
    cases outer <;>cases outer' <;>first|rfl|norm_num [leftPos] at x

theorem right_injective (w:ℕ):Function.Injective (@rightPos m w):=by
  rintro (⟨i,v⟩|i) (⟨j,u⟩|j) eq
  all_goals have y:=congrArg (Prod.snd : Point→ℤ) eq;dsimp only [rightPos,move] at y
  · have a:=(right_table.2 v).2.2;have b:=(right_table.2 u).2.2
    have ij:i=j:=Fin.ext (by omega);subst j
    exact congrArg (Right.cell i) (right_table.1 (cancel _ eq))
  · have a:=(right_table.2 v).2.2;omega
  · have b:=(right_table.2 u).2.2;omega
  · exact congrArg Right.join (Fin.ext (by omega))

theorem mid_injective:Function.Injective (midPos T):=by
  rintro (⟨i,v⟩|⟨i,r,s⟩) (⟨j,u⟩|⟨j,t,w⟩) eq
  all_goals have x:=congrArg (Prod.fst : Point→ℤ) eq;dsimp only [midPos,move] at x
  · have a:=(mid_table.2 v).1;have b:=(mid_table.2 v).2.1
    have c:=(mid_table.2 u).1;have d:=(mid_table.2 u).2.1
    have ij:i=j:=Fin.ext (by omega);subst j
    exact congrArg (Mid.cell i) (mid_table.1 (cancel _ eq))
  · have a:=(mid_table.2 v).1;have b:=(mid_table.2 v).2.1;omega
  · have a:=(mid_table.2 u).1;have b:=(mid_table.2 u).2.1;omega
  · have ij:i=j:=Fin.ext (by omega);subst j
    have y:=congrArg (Prod.snd : Point→ℤ) eq;dsimp only [midPos,move] at y
    have a:=s.isLt;have b:=w.isLt
    have rt:r=t:=Fin.ext (by omega);subst t
    exact congrArg (Mid.pin i r) (Fin.ext (by omega))

theorem left_bounds (u:Left q): (leftPos u).1<180 ∧ 100≤(leftPos u).2 ∧ (leftPos u).2≤100+400*(q:ℤ):=by
  rcases u with ⟨i,v⟩|⟨c,b⟩
  · obtain ⟨_,x,lo,hi⟩:=left_table.2 v;have h:=i.rev.isLt;dsimp only [leftPos,move];omega
  · have h:=c.isLt;cases b <;>dsimp only [leftPos] <;> omega

theorem right_bounds (w:ℕ) (u:Right m):180+(w:ℤ)<(rightPos w u).1 ∧ 100≤(rightPos w u).2 ∧ (rightPos w u).2≤100+1200*(m:ℤ):=by
  rcases u with ⟨i,v⟩|c
  · obtain ⟨x,_,lo,hi⟩:=right_table.2 v;have h:=i.isLt;dsimp only [rightPos,move];omega
  · have h:=c.isLt;dsimp only [rightPos];omega

theorem mid_bounds (u:Mid (3*m) (K T)):
    180≤(midPos T u).1 ∧ (midPos T u).1≤180+(Strip.width T:ℤ) ∧ 100≤(midPos T u).2 ∧ (midPos T u).2≤100+1200*(m:ℤ):=by
  rcases u with ⟨i,v⟩|⟨c,r,s⟩
  · obtain ⟨x,y,lo,hi⟩:=mid_table.2 v;have h:=i.isLt;have ht:=room T i
    dsimp only [midPos,move,Strip.width];push_cast;omega
  · have h:=c.isLt;have j:=r.isLt;have z:=s.isLt
    dsimp only [midPos,Strip.width];push_cast;omega

private def zone (w m:ℕ) (p:Point):Fin 5:=if p.2<100 then 0 else if 100+1200*(m:ℤ)<p.2 then 4 else if p.1<180 then 1 else if 180+(w:ℤ)<p.1 then 3 else 2
private def tag:Atom q m k→Fin 5|.lower _=>0|.left _=>1|.mid _=>2|.right _=>3|.upper _=>4
private theorem zone_position (a:Atom (3*m) m (K T)):zone (Strip.width T) m (position T a)=tag a:=by
  rcases a with l|c|r|b|i
  · obtain ⟨x,y,z⟩:=left_bounds l;push_cast at z
    simp only [zone,position,tag,if_neg (not_lt.mpr y),if_neg (by omega : ¬100+1200*(m:ℤ)<(leftPos l).2),if_pos x]
  · obtain ⟨x,x',y,z⟩:=mid_bounds T c
    simp only [zone,position,tag,if_neg (not_lt.mpr y),if_neg (not_lt.mpr z),if_neg (not_lt.mpr x),if_neg (not_lt.mpr x')]
  · obtain ⟨x,y,z⟩:=right_bounds (Strip.width T) r
    simp only [zone,position,tag,if_neg (not_lt.mpr y),if_neg (not_lt.mpr z),if_neg (by omega : ¬(rightPos (Strip.width T) r).1<180),if_pos x]
  · rfl
  · dsimp only [zone,position,tag,Strip.height];push_cast;split_ifs <;>omega

theorem injective:Function.Injective (position T):=by
  intro a b eq
  have tagEq:tag a=tag b:=(zone_position T a).symm.trans ((congrArg (zone (Strip.width T) m) eq).trans (zone_position T b))
  cases a <;>cases b <;>try (have bad:=congrArg (Fin.val : Fin 5→ℕ) tagEq;norm_num [tag] at bad)
  all_goals first|exact congrArg Atom.left (left_injective eq)|exact congrArg Atom.mid (mid_injective T eq)|exact congrArg Atom.right (right_injective _ eq)|skip
  · rename_i i j;have x:=congrArg (Prod.fst : Point→ℤ) eq
    cases i <;>cases j <;>try rfl
    · change (100:ℤ)=230+(Strip.width T:ℤ) at x;omega
    · change 230+(Strip.width T:ℤ)=100 at x;omega
  · rename_i i j;have x:=congrArg (Prod.fst : Point→ℤ) eq
    apply congrArg Atom.upper;apply Fin.ext;dsimp only [position] at x
    have h:=i.isLt;have h':=j.isLt;have w:900≤Strip.width T:=by unfold Strip.width;omega
    split_ifs at x <;>simp_all <;>omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.injective
