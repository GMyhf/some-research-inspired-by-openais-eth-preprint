import Paper7.DNNFOriginalSourcePlan

/-! The raw source names are finite binary words. These lemmas recover the
same typed variables as the ordinary parser, transport the canonical order,
and connect the actual physical coordinate bank to each ordinary bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation BitRows
variable {I V W : Type} {m n : ℕ}

def repr (e : V ≃ Fin m) (x : V) : BitVec (addressWidth m) :=
  BitVec.ofNatLT (e x).val ((e x).isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) m))

def recover (e : V ≃ Fin m) (b : BitVec (addressWidth m)) : Option V :=
  if h : b.toNat<m then some (e.symm ⟨b.toNat,h⟩) else none

def liftValues (e : V ≃ Fin m) (z : V→Bool) (b : BitVec (addressWidth m)) := (recover e b).elim false z

@[simp] theorem repr_nat (e : V ≃ Fin m) (x : V) : (repr e x).toNat=(e x).val := rfl

theorem repr_injective (e : V ≃ Fin m) : Function.Injective (repr e) :=
  fun x y h => e.injective (Fin.ext (by simpa only [repr_nat] using congrArg (fun b : BitVec (addressWidth m) => b.toNat) h))

@[simp] theorem recover_repr (e : V ≃ Fin m) (x : V) : recover e (repr e x)=some x := by
  simp [recover,(e x).isLt]

theorem repr_recover (e : V ≃ Fin m) (b : BitVec (addressWidth m)) (h : b.toNat<m) :
    (recover e b).map (repr e)=some b := by
  simp only [recover,dif_pos h,Option.map_some,Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [repr_nat]

def unpack (e : V ≃ Fin m) (xs : List (BitVec (addressWidth m))) := xs.filterMap (recover e)

theorem unpack_round_trip (e : V ≃ Fin m) (xs : List (BitVec (addressWidth m))) (fit : ∀ x∈xs,x.toNat<m) :
    (unpack e xs).map (repr e)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cell := repr_recover e x (fit x List.mem_cons_self)
    have tail := ih (fun z hz => fit z (List.mem_cons_of_mem _ hz))
    cases h : recover e x with
    | none => simp [h] at cell
    | some y =>
      have eq : repr e y=x := by simpa [h] using cell
      simpa [unpack,List.filterMap_cons,h,eq] using tail

theorem insert_map (e : V ≃ Fin m) (f : W ≃ Fin n) (g : V→W)
    (ord : ∀ x y,f (g x)<f (g y) ↔ e x<e y) (x : V) (xs : List V) :
    insert f (g x) (xs.map g) = (insert e x xs).map g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases l : e x<e y <;> by_cases r : e y<e x <;> simp [insert,ord,l,r,ih]

theorem sort_map (e : V ≃ Fin m) (f : W ≃ Fin n) (g : V→W)
    (ord : ∀ x y,f (g x)<f (g y) ↔ e x<e y) (xs : List V) :
    sort f (xs.map g)=(sort e xs).map g := by
  induction xs with | nil => rfl | cons x xs ih => simp [sort,ih,insert_map e f g ord]

def typedNames (e : V ≃ Fin m) (v : I→Bool) (raw : List (BitRows.Name I (addressWidth m))) :=
  unpack e (raw.map (keyValue v))

theorem words_typed [DecidableEq V] (e : V ≃ Fin m) (v : I→Bool) (raw : List (BitRows.Name I (addressWidth m)))
    (fit : ∀ p∈raw,(keyValue v p).toNat<m) :
    words v raw=(Coordinates.listing e (typedNames e v raw).toFinset).values.map (repr e) := by
  have R : (typedNames e v raw).map (repr e)=raw.map (keyValue v) := unpack_round_trip e _ (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact fit p hp)
  change sort (order _) (raw.map (keyValue v)) = _
  rw [←R,sort_map e (order _) (repr e) (fun _ _ => Iff.rfl),sort_listing]

theorem bank_map (e : V ≃ Fin m) (w : ℕ) (xs : List V) :
    wordBank w (xs.map (repr e)) = bankPins e xs := by
  funext ⟨i,p⟩
  cases p <;> cases eq : xs[i.val]? <;> simp [wordBank,bankPins,fields,pins,wordValue,List.getElem?_map,eq]

theorem raw_typed_bank [DecidableEq V] (e : V ≃ Fin m) (v : I→Bool) (w : ℕ)
    (raw : List (BitRows.Name I (addressWidth m))) (fit : ∀ p∈raw,(keyValue v p).toNat<m) :
    (rawBank w raw).run v=bankPins e (Coordinates.listing e (typedNames e v raw).toFinset).values := by
  rw [rawBank_value,words_typed e v raw fit,bank_map]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.words_typed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_typed_bank
