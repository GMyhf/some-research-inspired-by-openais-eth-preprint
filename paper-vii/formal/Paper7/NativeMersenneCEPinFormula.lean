import Paper7.NativeMersenneCEPinnedEdges

/-! The original unary pins reduce to two tests on the printed packet
symbols and the ordinary slot number. The row at physical slot one
is the only opposite-group row whose local Cauchy entry is a unit. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows

theorem one_address (a:ℕ) (room:2<2^a) (v:Fin (2^a)):
    rootPoint a=((2^a+2-v.val:ℕ):Word (a+1)) ↔ v.val=1:=by
  have positive:0<a:=by
    by_contra! h
    have z:a=0:=by omega
    simp [z] at room
  have small:2^a+2-v.val<2^(a+1):=by rw [pow_succ];omega
  rw [←(ZMod.val_injective (2^(a+1))).eq_iff,root_val a positive,ZMod.val_natCast,Nat.mod_eq_of_lt small]
  have := v.isLt
  omega

theorem col_formula (a k:ℕ) (S:Symbols B 64) (p:Fin B) (v:Fin (2^a)):
    colAt a k S p v=decide (S p false≠S p true ∧ v.val=2):=by
  by_cases h:S p false=S p true
  · simp [colAt,physicalPins,h]
  · simp [colAt,physicalPins,h,sourceBit]

theorem row_formula (a k:ℕ) (room:2<2^a) (S:Symbols B 64) (p:Fin B) (v:Fin (2^a)):
    rowAt a k S p v=decide (S p false≠S p true ∧ ((v.val%2=0 ∧ v.val<2*k) ∨ v.val=1)):=by
  by_cases h:S p false=S p true
  · simp [rowAt,physicalPins,h]
  · let g:=rowTag S 0 p v
    let i:=(rowSlots a S p g).symm ⟨v,rfl⟩
    have out:(rowSlots a S p g i).val.val=v.val:=
      congrArg (fun y=>Subtype.val y |>.val) ((rowSlots a S p g).apply_symm_apply ⟨v,rfl⟩)
    have loc:rootPoint a=localAddress a S p g i ↔ v.val=1:=by
      unfold localAddress;rw [out];apply one_address _ room
    change (physicalPins a k S p g).1 i=_
    rw [physicalPins,if_neg h]
    dsimp only
    by_cases even:v.val%2=0
    · have di:digit 0 v.val=false:=by simp [digit,even]
      have tag:g=S p true:=by change S p (!(digit 0 v.val))=_;rw [di];rfl
      rw [if_pos tag,out]
      apply decide_eq_decide.mpr;omega
    · have odd_:v.val%2=1:=by omega
      have di:digit 0 v.val=true:=by simp [digit,odd_]
      have tag:g=S p false:=by change S p (!(digit 0 v.val))=_;rw [di];rfl
      rw [if_neg (show g≠S p true from tag ▸ h),if_pos tag]
      simp [h,even,loc]

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.row_formula
#print axioms Paper7.NativeMersenne.GraphFirst.col_formula
