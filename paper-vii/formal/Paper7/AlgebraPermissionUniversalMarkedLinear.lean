import Paper7.AlgebraPermissionUniversalLinearOriginal
import Paper7.AlgebraPermissionUniversalMarkerRows

/-! The true linear four-slot instance after appending the opposite
singletons. Recover the input count from the fixed-minus-one word by
dividing out the nonzero signed Lucas marker before modular readout. -/
namespace Paper7.PermissionUniversalMarkedLinear
open DefinitionalCNF CNFCloning PermissionUniversalAugmentedSize PermissionUniversalLinearRanges
  PermissionUniversalLinearGeometry PermissionUniversalLinearChild PermissionUniversalSoft PermissionUniversalPath
  PermissionUniversalMarkedCNF
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G" => encode F
local notation "Gm" => marked (encode F)
local notation "n" => Fintype.card V

theorem many:n≤old Gm:=by
  have inj:Function.Injective (fun v:V=>(Sum.inl (root F v):Clone F⊕Unit)):=fun _ _ eq=>congrArg Sigma.fst (Sum.inl.inj eq)
  exact (Fintype.card_le_of_injective _ inj).trans (Fintype.card_le_of_surjective _
    (PermissionUniversalMarkedInstance.used (PermissionUniversalSize.positive_occ F)))

noncomputable def geometry (three:∀C∈F,C.length≤3):Geometry Gm n:=
  Classical.choice (PermissionUniversalLinearGeometry.nonempty Gm n
    (PermissionUniversalMarkerRows.degree G (PermissionUniversalLinearOriginal.small F))
    (PermissionUniversalMarkerRows.three G (encode_width F three)) (many F))

noncomputable def read (p d k b e j stripped:ℕ) (w:FinitePrecision.Word p):ℕ:=
  let z:ℤ:=(((PermissionUniversalPathRead.unit p b e j)⁻¹:((FinitePrecision.Word p)ˣ)):FinitePrecision.Word p)*w |>.valMinAbs
  ((-(seq d).2:ZMod (modulus d))^stripped*((z/(2:ℤ)^k/(-2*(seq (2*d)).1):ℤ):ZMod (modulus d))).val

variable (three:∀C∈F,C.length≤3)
local notation "geo" => geometry F three

theorem recovered (rank p H dt:ℕ):
    let w:=precision Gm n p H dt
    (∀x,¬Holds (aug Gm n) x) ∧
    read w (length_ n) (k0 Gm n) (b3 Gm n geo w) (b5 Gm n geo) (b19 Gm n) (old G)
      (word Gm n geo w rank)=Fintype.card {x:V→Bool // Holds F x}:=by
  let w:=precision Gm n p H dt
  let d:=length_ n
  let K:=k0 Gm n
  refine ⟨fun x h=>terminal G _ ((PermissionUniversalAuxCNF.at_input Gm (pairs n) x).mp h).1,?_⟩
  have rr:=ranges Gm n (many F)
  have fit:=PermissionUniversalPathHeight.fits (2*pairs n) K (m Gm n) w (formula Gm)
    (PermissionUniversalFormula.boolean_rows Gm (PermissionUniversalMarkedInstance.used (PermissionUniversalSize.positive_occ F)))
    rr.2.2.1 rr.2.1 (by unfold m PermissionUniversalSchedule.mass;positivity) (active Gm n p H dt)
  have mark:soft (formula Gm) (mat^d)=soft (formula G) (mat^d)*(-2*(seq (2*d)).1):=by
    rw [factor,←PermissionUniversalMark.spin,PermissionUniversalMark.path_factor]
  have nz:-2*(seq (2*d)).1≠0:=by
    have pos:(2:ℕ)≤d:=by have z:=(selected n).1;dsimp only [d];omega
    obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le pos
    rw [←PermissionUniversalMark.path_factor,hi,Nat.add_comm 2 i];exact PermissionUniversalMark.path_nonzero i
  have bh:Fintype.card {x:V→Bool // Holds F x}<modulus d:=(PermissionUniversalFormula.limit F).trans_lt
    (PermissionUniversalPathRead.length n d (selected n).1)
  have cut:=PermissionUniversalPathRead.clear w K (b3 Gm n geo w) (b5 Gm n geo) (b19 Gm n)
    (soft (formula Gm) (mat^d)) fit
  rw [physical]
  dsimp only [read]
  rw [cut]
  change ((-(seq d).2:ZMod (modulus d))^(old G)*((soft (formula Gm) (mat^d)/(-2*(seq (2*d)).1):ℤ):ZMod (modulus d))).val=_
  rw [mark,Int.mul_ediv_cancel _ nz,PermissionUniversalPath.decode,PermissionUniversalFormula.models,
    Fintype.card_congr (solutionEquiv F),Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt bh]

#print axioms recovered
end Paper7.PermissionUniversalMarkedLinear
