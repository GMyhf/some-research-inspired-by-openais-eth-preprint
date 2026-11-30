import Paper7.NativeDfsChildSites
import Paper7.NativeDfsPortWords
/-! A retained vertex sends precisely the same ordered sequence of
physical port bits as its parent. This applies to both halves, even
when a parent edge contributes both halves to the selected group. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PortWords
open NativePhysicalSlots
variable {E V H G:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin H) (r:Fin V→Fin G) (c:Fin H→Fin G) (g:Fin G)

abbrev Rows (v:Fin V):={i:Fin E//x i=v}
abbrev Cols (h:Fin H):={i:Fin E//y i=h}

def rowMap (v:{v:Fin V//r v=g}) (i:Rows x v.val):{j:Fin (childE x y r c g)//leftID x y r c g j=oldNumber r c g (.inl v)}:=by
  let k:{e:Fin E//r (x e)=g}:=⟨i.val,(congrArg r i.property).trans v.property⟩
  refine ⟨halfNumber x y r c g (.inl k),?_⟩
  rw [leftID,Equiv.symm_apply_apply];exact congrArg (fun p=>oldNumber r c g (Sum.inl p)) (Subtype.ext i.property)

def colMap (w:{w:Fin H//c w=g}) (i:Cols y w.val):{j:Fin (childE x y r c g)//leftID x y r c g j=oldNumber r c g (.inr w)}:=by
  let k:{e:Fin E//c (y e)=g}:=⟨i.val,(congrArg c i.property).trans w.property⟩
  refine ⟨halfNumber x y r c g (.inr k),?_⟩
  rw [leftID,Equiv.symm_apply_apply];exact congrArg (fun p=>oldNumber r c g (Sum.inr p)) (Subtype.ext i.property)

theorem row_sorted (v:{v:Fin V//r v=g}):StrictMono (rowMap x y r c g v):=by
  intro i j lt;change (number (r∘x) g ⟨i.val,_⟩).val<(number (r∘x) g ⟨j.val,_⟩).val
  exact numbered (r∘x) g lt

theorem col_sorted (w:{w:Fin H//c w=g}):StrictMono (colMap x y r c g w):=by
  intro i j lt;change amount (r∘x) g+(number (c∘y) g ⟨i.val,_⟩).val<amount (r∘x) g+(number (c∘y) g ⟨j.val,_⟩).val
  exact Nat.add_lt_add_left (numbered (c∘y) g lt) _

theorem row_onto (v:{v:Fin V//r v=g}):Function.Surjective (rowMap x y r c g v):=by
  intro j;let N:=halfNumber x y r c g;let O:=oldNumber r c g
  have own:halfOwner x y r c g (N.symm j.val)=Sum.inl v:=O.injective j.property
  cases h:N.symm j.val with
  | inl k=>
    rw [h] at own
    have at_:x k.val=v.val:=congrArg Subtype.val (Sum.inl.inj own)
    exact ⟨⟨k.val,at_⟩,Subtype.ext ((congrArg N h.symm).trans (N.apply_symm_apply j.val))⟩
  | inr k=>rw [h] at own;exact False.elim (Sum.noConfusion own)

theorem col_onto (w:{w:Fin H//c w=g}):Function.Surjective (colMap x y r c g w):=by
  intro j;let N:=halfNumber x y r c g;let O:=oldNumber r c g
  have own:halfOwner x y r c g (N.symm j.val)=Sum.inr w:=O.injective j.property
  cases h:N.symm j.val with
  | inr k=>
    rw [h] at own
    have at_:y k.val=w.val:=congrArg Subtype.val (Sum.inr.inj own)
    exact ⟨⟨k.val,at_⟩,Subtype.ext ((congrArg N h.symm).trans (N.apply_symm_apply j.val))⟩
  | inl k=>rw [h] at own;exact False.elim (Sum.noConfusion own)

theorem row_word (v:{v:Fin V//r v=g}) (σ:Fin (childE x y r c g)→Bool):
    word (leftID x y r c g) (oldNumber r c g (.inl v)) σ=List.ofFn (fun j=>σ (rowMap x y r c g v (edgeAt x v.val j)).val):=
  transport x v.val _ _ _ (row_sorted x y r c g v) (row_onto x y r c g v) σ

theorem col_word (w:{w:Fin H//c w=g}) (σ:Fin (childE x y r c g)→Bool):
    word (leftID x y r c g) (oldNumber r c g (.inr w)) σ=List.ofFn (fun j=>σ (colMap x y r c g w (edgeAt y w.val j)).val):=
  transport y w.val _ _ _ (col_sorted x y r c g w) (col_onto x y r c g w) σ
end Paper7.NativeDfsNetwork.PortWords
#print axioms Paper7.NativeDfsNetwork.PortWords.row_word
#print axioms Paper7.NativeDfsNetwork.PortWords.col_word
