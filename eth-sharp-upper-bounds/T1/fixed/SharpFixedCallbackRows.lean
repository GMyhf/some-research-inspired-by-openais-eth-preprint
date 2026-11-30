import SharpFixedIncidenceBank
import SharpFixedBankKeys

namespace SharpETH.Fixed.Incidence
open NativeTable

structure CallbackShape (N : ℕ) where
  bound : ℕ
  width : ℕ
  id : Fin N → List Bool
  idWidth : ∀ i, (id i).length=width
  idDistinct : Function.Injective id
  degree : Fin N → ℕ
  small : ∀ i, degree i≤bound
  eval : Fin N → List Bool → Bool

def callbackRows (s : CallbackShape N) : List (List Bool × Bool) :=
  (List.finRange N).flatMap (fun i =>
    (masks (s.degree i)).map (fun b=>(bankKey s.bound (s.id i) b,s.eval i b)))

theorem callback_hit (s : CallbackShape N) (i : Fin N) (b : List Bool)
    (h : b.length=s.degree i) : (bankKey s.bound (s.id i) b,s.eval i b) ∈ callbackRows s := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_map.mpr ⟨b,(mem_masks ..).mpr h,rfl⟩⟩

theorem key_same_id (s : CallbackShape N) (i j : Fin N) (x y : List Bool)
    (h : bankKey s.bound (s.id i) x=bankKey s.bound (s.id j) y) : i=j := by
  have same := congrArg (List.take s.width) h
  have keyRead (k : Fin N) (b : List Bool) :
      (bankKey s.bound (s.id k) b).take s.width = s.id k := by
    rw [←s.idWidth k,bankKey,List.append_assoc,List.take_left]
  exact s.idDistinct ((keyRead i x).symm.trans (same.trans (keyRead j y)))

theorem key_same_bits (s : CallbackShape N) (i j : Fin N) (x y : List Bool)
    (hx : x.length=s.degree i) (hy : y.length=s.degree j)
    (h : bankKey s.bound (s.id i) x=bankKey s.bound (s.id j) y) : x=y := by
  have hi := key_same_id s i j x y h
  subst j
  exact (injective_fixed_key (s.idWidth i) (s.idWidth i) hx hy h).2

theorem row_key_length (s : CallbackShape N) (u : List Bool × Bool)
    (h : u ∈ callbackRows s) : u.1.length=s.width+s.bound := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hi
  rw [←he]
  have eq := (mem_masks ..).mp hb
  simp only [bankKey,List.length_append,List.length_replicate,s.idWidth]
  have le := s.small i
  omega

theorem callback_distinct (s : CallbackShape N) :
    ((callbackRows s).map Prod.fst).Nodup := by
  unfold callbackRows
  rw [List.map_flatMap]
  simp only [List.map_map]
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (masks_nodup _).map_on (fun x hx y hy h =>
      key_same_bits s i i x y ((mem_masks ..).mp hx) ((mem_masks ..).mp hy) h)
  · apply (List.nodup_finRange N).imp
    intro i j ne u hu hv
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hu
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hv
    exact ne (key_same_id s i j a b (ha.trans hb.symm))

theorem callback_exact (s : CallbackShape N) (i : Fin N) (b : List Bool)
    (h : b.length=s.degree i) :
    scan (bankKey s.bound (s.id i) b) (callbackRows s)=[s.eval i b] :=
  scan_single _ _ _ (callback_distinct s) (callback_hit s i b h)

theorem callback_rows_bound (s : CallbackShape N) :
    (callbackRows s).length ≤ N*2^s.bound := by
  unfold callbackRows
  have h (js : List (Fin N)) :
      (js.flatMap (fun i=>(masks (s.degree i)).map fun b=>
        (bankKey s.bound (s.id i) b,s.eval i b))).length ≤ js.length*2^s.bound := by
    induction js with
    | nil => simp
    | cons j tl hi =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,masks_length,
        List.length_cons,Nat.add_mul,Nat.one_mul]
      have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (s.small j)
      omega
  simpa only [List.length_finRange] using h (List.finRange N)
#print axioms callback_hit
#print axioms key_same_id
#print axioms key_same_bits
#print axioms row_key_length
#print axioms callback_distinct
#print axioms callback_exact
#print axioms callback_rows_bound
end SharpETH.Fixed.Incidence


