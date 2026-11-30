import Paper7.DNNFOriginalSourceRelabel

/-! The physical input ports are positional. Their tree paths and list
indices depend only on the parsed grammar and list lengths. Addresses and
polarities are read from the actual parsed source at those positions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinarySource OrdinaryFile.Writer BitRows BitStream WordSimulation DefinitionalCNF
variable {I V : Type} {m a : ℕ}

inductive SourcePin (a : ℕ) where
  | bag (path : List Bool) (i : ℕ) (digit : Fin a)
  | literal (row col : ℕ) (digit : Fin a)
  | polarity (row col : ℕ)

def nameAt : Shape V→List Bool→ℕ→Option V
  | .bag b,[],i => b[i]?
  | .attach p _,false::path,i => nameAt p path i
  | .attach _ q,true::path,i => nameAt q path i
  | _,_,_ => none

def sourcePins (s : Shape (Fin m)) (F : CNF (Fin m)) : SourcePin (addressWidth m)→Bool
  | .bag p i j => (nameAt s p i).elim false (fun x=>addressBits x j)
  | .literal row col j => (F[row]?.bind (fun c=>c[col]?)).elim false (fun l=>addressBits l.1 j)
  | .polarity row col => (F[row]?.bind (fun c=>c[col]?)).elim false Prod.snd

def shapePins (a : ℕ) (at_ : List Bool→ℕ→Fin a→I) : Shape V→Shape (BitRows.Name I a)
  | .bag b => .bag (List.ofFn (fun i : Fin b.length=>at_ [] i.val))
  | .attach p q => .attach (shapePins a (fun path=>at_ (false::path)) p) (shapePins a (fun path=>at_ (true::path)) q)

def fixedShape (a : ℕ) (s : Shape V) := shapePins a (SourcePin.bag (a := a)) s

def formulaPins (a : ℕ) (F : CNF V) := List.ofFn (fun r : Fin F.length =>
  List.ofFn (fun k : Fin (F.get r).length => Signed.mk (SourcePin.literal (a := a) r k) (.polarity r k)))

def wordOfFin (x : Fin m) : BitVec (addressWidth m) := repr (Equiv.refl _) x

theorem key_bits (v : I→Bool) (p : BitRows.Name I a) (x : BitVec a)
    (agrees : ∀j,v (p j)=x.getLsbD j.val) : keyValue v p=x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bitWord_digit (v ∘ p) ⟨j,hj⟩).trans (agrees ⟨j,hj⟩)

theorem shapePins_value (at_ : List Bool→ℕ→BitRows.Name I (addressWidth m)) (v : I→Bool) (s : Shape (Fin m))
    (ok : ∀ p i x,nameAt s p i=some x→keyValue v (at_ p i)=wordOfFin x) :
    actualTree v (shapePins _ at_ s)=(renameShape wordOfFin s).asTree := by
  induction s generalizing at_ with
  | bag b =>
    have eq : ((List.ofFn (fun i : Fin b.length=>at_ [] i.val)).map (keyValue v))=b.map wordOfFin := by
      apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        simp only [List.getElem_map,List.getElem_ofFn]
        exact ok [] j _ (List.getElem?_eq_getElem _)
    exact congrArg (fun bs : List (BitVec (addressWidth m))=>Tree.single ⟨bs.toFinset,∅⟩) eq
  | attach p q hp hq =>
    exact congrArg₂ Tree.attach (hp _ (fun path=>ok (false::path))) (hq _ (fun path=>ok (true::path)))

theorem sourceBag_value (s : Shape (Fin m)) (F : CNF (Fin m)) :
    actualTree (sourcePins s F) (fixedShape (addressWidth m) s)=(renameShape wordOfFin s).asTree := by
  apply shapePins_value
  intro path i x hx
  apply key_bits
  intro j
  simp only [sourcePins,hx,Option.elim_some]
  rfl

theorem sourceFormula_value (s : Shape (Fin m)) (F : CNF (Fin m)) :
    (formulaPins (addressWidth m) F).map (List.map (actual (sourcePins s F)))=rename wordOfFin F := by
  apply List.ext_getElem
  · simp [formulaPins,rename]
  · intro r h₁ h₂
    simp only [formulaPins,List.getElem_map,List.getElem_ofFn,rename]
    apply List.ext_getElem
    · simp
    · intro j h₃ h₄
      simp only [List.getElem_map,List.getElem_ofFn]
      have hr : r<F.length := by simpa [rename] using h₂
      have hj : j<F[r].length := by simpa using h₄
      have access : F[r]?.bind (fun c=>c[j]?) = some F[r][j] := by simp [List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hj]
      apply Prod.ext
      · apply key_bits
        intro h
        simp only [sourcePins,access,Option.elim_some]
        rfl
      · simp [actual,sourcePins,access]

theorem shapePins_leaves (at_ : List Bool→ℕ→Fin a→I) (s : Shape V) :
    leaves (shapePins a at_ s)=leaves s := by
  induction s generalizing at_ with | bag => rfl | attach p q hp hq => exact congrArg₂ Nat.add (hp _) (hq _)

theorem shapePins_occurrences (at_ : List Bool→ℕ→Fin a→I) (s : Shape V) :
    (occurrences (shapePins a at_ s)).length=(occurrences s).length := by
  induction s generalizing at_ with
  | bag => simp [shapePins,occurrences]
  | attach p q hp hq => simp [shapePins,occurrences,hp,hq]

theorem shapePins_height (at_ : List Bool→ℕ→Fin a→I) (s : Shape V) :
    height (shapePins a at_ s)=height s := by
  induction s generalizing at_ with | bag => rfl | attach p q hp hq => simp [shapePins,height,hp,hq]

theorem source_fit (s : Shape (Fin m)) (F : CNF (Fin m)) (p : BitRows.Name (SourcePin (addressWidth m)) (addressWidth m))
    (h : p∈occurrences (fixedShape _ s)) : (keyValue (sourcePins s F) p).toNat<m := by
  have member : keyValue (sourcePins s F) p ∈ (actualTree (sourcePins s F) (fixedShape _ s)).scope := by
    rw [scope_occurrences]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem h)
  rw [sourceBag_value,rename_scope] at member
  obtain ⟨x,_,eq⟩ := Finset.mem_image.mp member
  rw [←eq]
  exact x.isLt

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.sourceBag_value
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.sourceFormula_value
