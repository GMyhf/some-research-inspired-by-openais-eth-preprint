import Paper7.CNFCloning
import Mathlib.Logic.Equiv.Prod

/-! Keep only originally occurring variables without adding any clone edge.
The clause order, each literal occurrence and polarity are unchanged.
All discarded declared variables contribute independent binary choices. -/
namespace Paper7.PermissionExposedUsed
open DefinitionalCNF CNFCloning
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V)

abbrev Used:={v:V // v∈Set.range (owner F)}
abbrev Unused:={v:V // v∉Set.range (owner F)}
def tag (e:Position F):Used F:=⟨owner F e,⟨e,rfl⟩⟩
def oneClause (c:Fin F.length):Clause (Used F):=List.ofFn (fun j:Fin F[c].length=>(tag F ⟨c,j⟩,F[c][j].2))
def trimmed:CNF (Used F):=List.ofFn (oneClause F)
theorem length_:(trimmed F).length=F.length:=List.length_ofFn
def clauseId:Fin F.length≃Fin (trimmed F).length:=finCongr (length_ F).symm
theorem at_row (c:Fin F.length):(trimmed F)[clauseId F c]=oneClause F c:=by simp [trimmed,clauseId]
theorem row_length (c:Fin F.length):(oneClause F c).length=F[c].length:=List.length_ofFn
def places:Position F≃Position (trimmed F):=
  (Equiv.sigmaCongrRight (fun c=>finCongr ((row_length F c).symm.trans (congrArg List.length (at_row F c).symm)))).trans
    (Equiv.sigmaCongrLeft (β:=fun i:Fin (trimmed F).length=>Fin (trimmed F)[i].length) (clauseId F))
theorem literal (e:Position F):(trimmed F)[(places F e).1][(places F e).2]=(tag F e,F[e.1][e.2].2):=by
  rcases e with ⟨c,j⟩
  change (trimmed F)[clauseId F c][j.val]'_=(tag F ⟨c,j⟩,F[c][j].2)
  simp only [at_row,oneClause,List.getElem_ofFn]
theorem used:Function.Surjective (owner (trimmed F)):=by
  rintro ⟨v,e,he⟩;refine ⟨places F e,?_⟩
  apply Subtype.ext
  exact (congrArg (fun x:Literal (Used F)=>x.1.val) (literal F e)).trans he
theorem erase:rename Subtype.val (trimmed F)=F:=by
  apply List.ext_getElem
  · simp [rename,length_]
  · intro i hi hj
    let c:Fin F.length:=⟨i,hj⟩
    change ((trimmed F).map _)[i]=F[i]
    simp only [List.getElem_map]
    change ((trimmed F)[clauseId F c].map _)=F[c]
    rw [at_row]
    apply List.ext_getElem
    · simp [oneClause]
    · intro j hj _
      simp only [oneClause,List.getElem_map,List.getElem_ofFn,tag,owner]
      rfl
theorem degree (v:Used F):Fintype.card (Fiber (trimmed F) v)=Fintype.card (Fiber F v.val):=by
  let iso:= (places F).subtypeEquiv (p:=fun e=>owner F e=v.val) (q:=fun e=>owner (trimmed F) e=v) (by
    intro e;change _ ↔ ((trimmed F)[(places F e).1][(places F e).2]).1=v
    rw [literal];change (tag F e).val=v.val ↔ tag F e=v;exact Subtype.ext_iff.symm)
  exact (Fintype.card_congr iso).symm

theorem width (three:∀C∈F,C.length≤3):∀C∈trimmed F,C.length≤3:=by
  intro C hc;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc
  rw [row_length];exact three _ (List.getElem_mem ..)

theorem positive_clauses (noEmpty:[]∉F):F.length≤Fintype.card (Position F):=by
  let f:=fun p:Position F=>p.1
  have onto:Function.Surjective f:=by
    intro c
    have mem:F[c]∈F:=List.getElem_mem c.isLt
    have positive:0<F[c].length:=List.length_pos_iff.mpr (fun eq=>noEmpty (eq ▸ mem))
    exact ⟨⟨c,⟨0,positive⟩⟩,rfl⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f onto

theorem zero_of_empty [Fintype V] (bad:[]∈F):Fintype.card {x:V→Bool // Holds F x}=0:=by
  apply Fintype.card_eq_zero_iff.mpr;refine ⟨?_⟩
  rintro ⟨x,h⟩;exact Bool.noConfusion (h [] bad)

noncomputable def joined (a:Used F→Bool) (b:Unused F→Bool) (v:V):Bool:=
  if h:v∈Set.range (owner F) then a ⟨v,h⟩ else b ⟨v,h⟩
theorem restrict_used (a:Used F→Bool) (b:Unused F→Bool):(joined F a b∘Subtype.val)=a:=by
  funext v;exact dif_pos v.property
noncomputable def models:{x:V→Bool // Holds F x}≃({z:Used F→Bool // Holds (trimmed F) z}×(Unused F→Bool)) where
  toFun x:=(⟨x.val∘Subtype.val,by rw [←holds_rename,erase];exact x.property⟩,x.val∘Subtype.val)
  invFun z:=⟨joined F z.1.val z.2,by
    have h:Holds (rename Subtype.val (trimmed F)) (joined F z.1.val z.2):=by
      rw [holds_rename,restrict_used];exact z.1.property
    exact (congrArg (fun T:CNF V=>Holds T (joined F z.1.val z.2)) (erase F)).mp h⟩
  left_inv x:=by
    apply Subtype.ext;funext v
    change joined F (x.val∘Subtype.val) (x.val∘Subtype.val) v=x.val v
    unfold joined;split <;> rfl
  right_inv z:=by
    apply Prod.ext
    · apply Subtype.ext;exact restrict_used F z.1.val z.2
    · funext v;exact dif_neg v.property

theorem count [Fintype V]:Fintype.card {x:V→Bool // Holds F x}=
    Fintype.card {z:Used F→Bool // Holds (trimmed F) z}*2^Fintype.card (Unused F):=by
  rw [Fintype.card_congr (models F),Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
theorem used_count [Fintype V]:Fintype.card (Used F)≤Fintype.card (Position F):=by
  exact (Fintype.card_le_of_surjective _ (used F)).trans_eq (Fintype.card_congr (places F)).symm

#print axioms count
#print axioms places
#print axioms zero_of_empty
end Paper7.PermissionExposedUsed
