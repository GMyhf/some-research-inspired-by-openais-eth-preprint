import Paper7.AlgebraPermissionHighPieces

/-! Open the actual variable four-switch ring at its final fixed arc.
The remaining vertices of this ring, if present, are ordinary singleton
blocks. No case distinction on the mixed input's allowed paths is made. -/
namespace Paper7.PermissionHighOuter
open HCSwitch PermissionFourTables PermissionHighPieces PermissionBridgeCycles PermissionPathRelabel
open scoped Classical
noncomputable section
variable {k n:ℕ}(fit:4*k≤n+1)(C:Fin (n+1)×Fin (n+1)→Bool)
abbrev arena:=ring fit (Equiv.refl _)

theorem outside : Other (arena fit) (Fin.last n):=by
  intro b
  have neq(i:Fin 4)(hi:i.val<3):Fin.last n≠v (arena fit) b i:=by
    intro e;have h:=congrArg Fin.val e;change n=4*b.val+i.val at h;have:=b.isLt;omega
  exact ⟨neq 0 (by decide),neq 1 (by decide),neq 2 (by decide)⟩

theorem last_edge (x y:Fin k→Bool)(v:Fin (n+1)):
    table (arena fit) C x y (Fin.last n) v=decide ((0:Fin (n+1))=v):=by
  have rotation:(arena fit).tour (Fin.last n)=0:=by simp [arena,ring]
  simp only [table,connector _ _ _ (outside fit),rotation,ite_self]

def piece (x y:Fin k→Bool):Piece:=
  ⟨Fin (n+1),inferInstance,inferInstance,
    fun u v=>u≠Fin.last n ∧ v≠0 ∧ table (arena fit) C x y u v=true,0,Fin.last n⟩

def cut (x y:Fin k→Bool):Cycles (table (arena fit) C x y)≃
    Endpoints (piece fit C x y).allow (piece fit C x y).start (piece fit C x y).stop:=
  {toFun:=fun p=>by
       have eq:p.val.val (Fin.last n)=0:=((of_decide_eq_true ((last_edge fit C x y _).symm.trans (p.property _)))).symm
       exact ⟨p.val,eq,fun u ne=>⟨ne,fun no=>ne (p.val.val.injective (no.trans eq.symm)),p.property u⟩⟩
   invFun:=fun p=>⟨p.val,fun u=>by
       by_cases eq:u=Fin.last n
       · subst u;rw [last_edge];exact decide_eq_true p.property.1.symm
       · exact (p.property.2 u eq).2.2⟩
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}

theorem count (x y:Fin k→Bool):paths (piece fit C x y)=∏b,PermissionFourDeterminant.number (label (arena fit) C b) (x b) (y b):=
  (Nat.card_congr (cut fit C x y)).symm.trans (PermissionFourTables.soft _ _ _ _)

#print axioms last_edge
#print axioms cut
#print axioms count
end
end Paper7.PermissionHighOuter
