import Paper7.AlgebraPermissionUniversalMarkedCNF
import Paper7.AlgebraPermissionUniversalInstance

/-! Actual source U1a instances. First split occurrences parsimoniously,
then append the two contradictory clauses. Both the hidden word and
the Boolean terminal refer to that one resulting ordinary literal list. -/
namespace Paper7.PermissionUniversalMarkedInstance
open Finset SourceSeats SourceFormula DefinitionalCNF CNFCloning PermissionUniversalSchedule
  PermissionUniversalSoft PermissionUniversalRight PermissionUniversalDecode
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)

noncomputable abbrev rows:=PermissionUniversalMarkedCNF.marked (encode F)
noncomputable abbrev records:=Fintype.card (Clone F⊕Unit)+(rows F).length
noncomputable abbrev edges:=Fintype.card (Position (rows F))
noncomputable abbrev lam:=lambda (records F) (edges F)
noncomputable abbrev a:=lengthExp (records F) (edges F)
noncomputable abbrev offset:=a F-2
noncomputable abbrev blocks:=PermissionUniversalSchedule.copies (lam F) (a F)
noncomputable abbrev M:=mass (lam F)
omit [DecidableEq V] in
theorem span:offset F+2=a F:=Nat.sub_add_cancel (mesh (records F) (edges F)).1
noncomputable def assign:Position (rows F)×Bool↪Copies (blocks F):=
  PermissionUniversalSize.allocate (room (records F) (edges F))
noncomputable def label:Word (offset F+2) 64:=fun _=>0
omit [DecidableEq V] in
theorem size:Fintype.card (Seat (offset F+2) 64 (blocks F))=M F:=by
  rw [span];exact seat_mass (lam F) (a F) (mesh (records F) (edges F)).2.2
noncomputable def width (p h dt:ℕ):ℕ:=p+8*h*dt+8*M F*(a F+1)
noncomputable def scalar (n p h dt:ℕ):FinitePrecision.Word (width F p h dt):=
  PermissionUniversalWord.child (rows F) (label F) (assign F) n (width F p h dt)

theorem used {X:Type} {G:CNF X} (old:Function.Surjective (owner G)):
    Function.Surjective (owner (PermissionUniversalMarkedCNF.marked G)):=by
  let H:=PermissionUniversalMarkedCNF.marked G
  have witness (C:Clause (X⊕Unit)) (q:Literal (X⊕Unit)) (hc:C∈H) (hq:q∈C):
      ∃p:Position H,owner H p=q.1:=by
    obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hc
    obtain ⟨j,hj,eq'⟩:=List.getElem_of_mem hq
    refine ⟨⟨⟨i,hi⟩,⟨j,by change j<H[i].length;rw [eq];exact hj⟩⟩,?_⟩
    change (H[i][j]'_).1=q.1;simp only [eq,eq']
  intro x;cases x with
  | inl v=>
    obtain ⟨p,hp⟩:=old v
    let C:=G[p.1]
    let q:=C[p.2]
    let cast (q:Literal X):Literal (X⊕Unit):=(.inl q.1,q.2)
    have hc:C.map cast∈H:=List.mem_append_left _ (List.mem_map.mpr ⟨C,List.getElem_mem ..,rfl⟩)
    have hq:cast q∈C.map cast:=List.mem_map.mpr ⟨q,List.getElem_mem ..,rfl⟩
    obtain ⟨i,hi⟩:=witness _ _ hc hq
    exact ⟨i,hi.trans (congrArg Sum.inl hp)⟩
  | inr u=>
    cases u
    exact witness [(.inr (),false)] (.inr (),false) (List.mem_append_right _ (by simp)) (by simp)

theorem actual (n p h dt:ℕ):
    (∀z,¬Holds (rows F) z) ∧
    (((scalar F n p h dt).valMinAbs/2^(PermissionUniversalWord.power (rows F) (label F) (assign F) (width F p h dt)))/
      soft PermissionUniversalMark.mark (edge (coeff (offset F+2))))%(modulus (offset F+2):ℕ)=
      (Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  refine ⟨PermissionUniversalMarkedCNF.terminal _,?_⟩
  let G:=rows F
  let K:=PermissionUniversalWord.power G (label F) (assign F) (width F p h dt)
  have m:0<M F:=by dsimp [M,mass];positivity
  have mesh':=mesh (records F) (edges F)
  have prec:8*M F<width F p h dt:=by dsimp [width];nlinarith only [m,mesh'.1,Nat.mul_le_mul_left (M F) mesh'.1]
  have pkt:=PermissionUniversalSize.packets (label F) (assign F)
  rw [size] at pkt
  have col:=PermissionUniversalSize.group_columns (label F) (assign F) (sideOwner G)
    (PermissionUniversalWord.old G (width F p h dt)) ((label F) 0)
  rw [size] at col
  have cols:2*K≤M F:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans col
  have bound:=PermissionUniversalHeight.signed_height (offset F+2) K (M F) (formula G)
    (PermissionUniversalFormula.boolean_rows G (used (PermissionUniversalSize.positive_occ F))) cols pkt (by omega) m
  have fit:Fintype.card (Clone F)+1≤2^(offset F+2):=by
    rw [span];apply le_trans _ mesh'.2.1
    dsimp [records];rw [Fintype.card_sum];omega
  have small:=PermissionUniversalFormula.limit (encode F)
  have big:2^(Fintype.card (Clone F))≤magnitude (offset F+2):=
    (Nat.pow_le_pow_right (by decide) (by omega:Fintype.card (Clone F)≤2^(offset F+2)-1)).trans (PermissionUniversalDecode.sizes _).1
  have range:Fintype.card {z:Clone F→Bool // Holds (encode F) z}<modulus (offset F+2):=by
    dsimp [modulus];omega
  have room:2^(4*M F+1)≤2^(width F p h dt):=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at room
  let A:=PermissionUniversalMark.combine (formula (encode F)) PermissionUniversalMark.mark
  have eq:soft A (edge (coeff (offset F+2)))=soft (formula G) (edge (coeff (offset F+2))):=by
    rw [PermissionUniversalMark.factors,PermissionUniversalMark.spin,PermissionUniversalMarkedCNF.factor]
  have fit':2*((2:ℤ)^K*soft A (edge (coeff (offset F+2)))).natAbs<2^(width F p h dt):=by rw [eq];omega
  have count:=PermissionUniversalMark.remove (offset F+2) K (width F p h dt) (formula (encode F)) _ (PermissionUniversalFormula.models (encode F)) range fit'
  change (((PermissionUniversalWord.child G _ _ n _).valMinAbs/2^K)/_)%_=_
  rw [PermissionUniversalWord.nominal,←eq]
  exact count.trans (congrArg (fun j:ℕ=>(j:ℤ)) (Fintype.card_congr (solutionEquiv F)))

#print axioms used
#print axioms actual
end Paper7.PermissionUniversalMarkedInstance
