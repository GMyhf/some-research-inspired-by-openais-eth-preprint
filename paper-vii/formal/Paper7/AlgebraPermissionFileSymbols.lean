import Paper7.AlgebraPermissionFileTemplate

/-! A bit outside the unique permission addresses is fixed throughout
the entire physical cube, including pointer bits and all clone links. -/
namespace Paper7.PermissionFileSymbols
open PermissionFilePins PermissionFileTemplate PermissionFileLayout PermissionIndexedFile
open HCPermissions HCSwitch OrdinaryPermissions
open scoped Classical
noncomputable section
variable {I:Type}
theorem only_index (xs:List (Tag I))(i:I){p q:ℕ}(limit:xs.countP (isOwner i)≤1)
    (a:xs[p]?=some (.inr i))(b:xs[q]?=some (.inr i)):p=q:=by
  induction xs generalizing p q with
  | nil=>simp at a
  | cons t xs ih=>
    have pos (k:ℕ)(found:xs[k]?=some (.inr i)):0<xs.countP (isOwner i):=
      List.countP_pos_iff.mpr ⟨_,List.mem_of_getElem? found,by simp [isOwner]⟩
    cases p with
    | zero=>
      cases q with
      | zero=>rfl
      | succ q=>
        have eq:t=.inr i:=Option.some.inj a
        have nz:=pos q b
        have yes:isOwner i t=true:=by simp [eq,isOwner]
        rw [List.countP_cons,if_pos yes] at limit
        omega
    | succ p=>
      cases q with
      | zero=>
        have eq:t=.inr i:=Option.some.inj b
        have nz:=pos p a
        have yes:isOwner i t=true:=by simp [eq,isOwner]
        rw [List.countP_cons,if_pos yes] at limit
        omega
      | succ q=>
        simp only [List.countP_cons] at limit
        exact congrArg Nat.succ (ih (by omega) a b)

theorem separates (s:Option (Tag I))(i:I)(law:∀f:I→Bool,s.map (val f)=some (f i)):
    s=some (.inr i):=by
  cases s with
  | none=>exact False.elim (Option.noConfusion (law (fun _=>false)))
  | some t=>cases t with
    | inl b=>have eq:b=(!b):=Option.some.inj (law (fun _=>!b));cases b <;> contradiction
    | inr j=>
      by_contra h
      have ne:j≠i:=by rintro rfl;contradiction
      have eq:=Option.some.inj (law (fun z=>decide (z=i)))
      change decide (j=i)=decide (i=i) at eq
      simp [ne] at eq

variable {N K:ℕ}(root:Fin N)
def symbols:List (Tag (Input N K)):=program (rows (template (K:=K) (loopless N) root))
theorem physical (data:Input N K→Bool):
    (symbols root).map (val data)=file (PhysicalCells.F root data):=file_values _ _
theorem owned (i:Input N K):(symbols root)[location root i]?=some (.inr i):=by
  apply separates;intro f
  rw [←List.getElem?_map,physical,read_all]
theorem where_ (i:Input N K){p:ℕ}(found:(symbols root)[p]?=some (.inr i)):p=location root i:=by
  apply only_index (symbols root) i _ found (owned root i)
  exact (unique (HamiltonianPorts.formula (loopless N) root) (mark (loopless N) root) wanted
    (bits (fun _=>true) (fun _ _=>true)) i).le
theorem other (p:ℕ)(outside:∀i:Input N K,p≠location root i)(f g:Input N K→Bool):
    (file (PhysicalCells.F root f))[p]?=(file (PhysicalCells.F root g))[p]?:=by
  rw [←physical,←physical,List.getElem?_map,List.getElem?_map]
  cases h:(symbols root)[p]? with
  | none=>rfl
  | some t=>cases t with | inl b=>rfl | inr i=>exact False.elim (outside i (where_ root i h))

#print axioms physical
#print axioms owned
#print axioms where_
#print axioms other
end
end Paper7.PermissionFileSymbols
