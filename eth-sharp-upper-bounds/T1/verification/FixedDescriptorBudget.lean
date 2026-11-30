import SharpFixedConcreteNativeJob
import Paper7.NativeDfsManuscript

/-! An actual typed CP74 source-size bridge. This does not produce the source file. -/
namespace SharpETH.Fixed.DescriptorBudget
noncomputable section
open scoped BigOperators
open Paper7
open Paper7.NativeDfsActive Paper7.NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsNetwork.Directory Paper7.NativeDfsNetwork.Directory.Creation
open SharpETH.Fixed.Concrete SharpETH.Fixed.ConcreteNative SharpETH.Fixed.Incidence
open SharpETH.Fixed.NativeIncidence SharpETH.Fixed.NativeCallbackBank

private theorem chain_length {W : Type} (ext ws : List W) :
    (chainScopes ext ws).length ≤ ws.length+1 := by
  induction ws generalizing ext with
  | nil => simp [chainScopes]
  | cons w ws ih =>
    cases ext with
    | nil => simp [chainScopes]
    | cons x xs =>
      cases xs with
      | nil => simp [chainScopes]
      | cons y ys =>
        simp only [chainScopes,List.length_cons]
        have h:=ih (w::ys)
        omega

private theorem mapped_flat_length {W I : Type} (xs : List I) (f : I → List W)
    (r : I → Nat) (h : ∀ i, (f i).length ≤ r i + 1) :
    (xs.flatMap f).length ≤ (xs.map r).sum+xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
    have q := h x
    omega

theorem rows_length {n : Nat} {F : Formula (Fin n)} (cs : List F) :
    (emittedRows cs).length ≤ cs.length+n+Fintype.card (Wire F) := by
  classical
  have h := mapped_flat_length (List.finRange n) (concreteChain cs) (LinkCount F)
    (fun i => by
      simpa only [concreteChain,internalList,List.length_ofFn] using
        chain_length (scanExternal F i cs) (internalList F i))
  have eq : ((List.finRange n).map (LinkCount F)).sum =
      Fintype.card (Σ i : Fin n, Fin (LinkCount F i)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [List.finRange, List.map_ofFn]
    exact List.sum_ofFn
  rw [eq,List.length_finRange] at h
  unfold emittedRows
  rw [List.length_append,List.length_map,Fintype.card_sum]
  omega

theorem clauses_card {n : Nat} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C ∈ cs) : F.card = cs.length := by
  classical
  have he : cs.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun C => List.mem_toFinset.mpr (hc C))
  have hl : cs.toFinset.card = cs.length := List.toFinset_card_of_nodup hd
  simpa only [he,Finset.card_univ,Fintype.card_coe] using hl

theorem concrete_bounds {n : Nat} {F : Formula (Fin n)} (cs : List F) (hd : cs.Nodup)
    (hc : ∀ C, C ∈ cs) (hn : 0<n) (k : Nat) (hk : ∀ C : F, C.val.card ≤ k) :
    let N := n+cs.length+1
    let q := input cs hd hc hn
    let kind := emittedKind cs
    let a := concrete_arity_guard cs hd hc hn k hk
    let s := nativeShape q kind (max k 3) a
    let raw := countingJob q (descriptor s n) kind
    let b := boundTable q kind (max k 3) a
    let V := 4*k+4
    let U := 7*V+24*(4*k+1)+1
    let D := 3+V*2^(max k 3)*(U+max k 3+1)
    let K := 2*D+2*U+max k 3+4
    raw.g.E ≤ (4*k+1)*N ∧ raw.g.V+raw.g.H ≤ V*N ∧ s.width ≤ U*N ∧
    (descriptor s n).length ≤ D*N^2 ∧ b.cap ≤ K*N^2 ∧
    manuscriptSize raw.g+1 ≤ (4*k+1+V+D+2)*N^2 := by
  intro N q kind a s raw b V U D K
  have nN : n ≤ N := by dsimp [N]; omega
  have mN : cs.length ≤ N := by dsimp [N]; omega
  have one : 1 ≤ N := by dsimp [N]; omega
  have nsq : N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N one
  have osq : 1 ≤ N^2 := one.trans nsq
  have hw0 := old_wire_bound F k hk
  rw [clauses_card cs hd hc] at hw0
  have hw : Fintype.card (Wire F) ≤ (2*k)*N := by
    exact (by simpa only [Nat.mul_assoc] using hw0 : Fintype.card (Wire F) ≤ (2*k)*cs.length).trans
      (Nat.mul_le_mul_left _ mN)
  have hr := rows_length cs
  have hi := actual_inventory_length cs hd hc
  have ht : (emittedRows cs).length+n+((inventory cs).length+n) ≤ V*N := by
    calc
      _ ≤ 2*Fintype.card (Wire F)+4*N := by
        dsimp only [N]
        omega
      _ ≤ 2*((2*k)*N)+4*N := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) _
      _ = V*N := by dsimp [V]; ring
  have he : edges q ≤ (4*k+1)*N := by
    dsimp [q]
    rw [exact_edge_extent cs hd hc hn, Nat.add_mul, Nat.one_mul, show 4*k=2*(2*k) by omega, Nat.mul_assoc]
    omega
  have hv : raw.g.V + raw.g.H ≤ V*N := ht
  have hwidth : s.width ≤ U*N := by
    change originWidth ((emittedRows cs).length+n+((inventory cs).length+n)) (edges q) ≤ _
    unfold originWidth charge
    calc
      _ ≤ 7*(V*N)+24*((4*k+1)*N)+N :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 ht) (Nat.mul_le_mul_left 24 he)) one
      _ = U*N := by dsimp [U]; ring
  have hrows : (callbackRows s).length ≤ (V*2^(max k 3))*N := by
    apply (callback_rows_bound s).trans
    change (((emittedRows cs).length+n)+((inventory cs).length+n))*2^(max k 3) ≤ _
    calc
      _ ≤ (V*N)*2^(max k 3) := Nat.mul_le_mul_right _ ht
      _ = _ := by ac_rfl
  have hslot : s.width+s.bound+1 ≤ (U+max k 3+1)*N := by
    change s.width+max k 3+1 ≤ _
    simp only [Nat.add_mul,Nat.one_mul]
    have hB := Nat.mul_le_mul_left (max k 3) one
    omega
  have hbits : (rowsBits s).length ≤ (V*2^(max k 3)*(U+max k 3+1))*N^2 := by
    rw [flat_word_length,pow_two]
    refine (Nat.mul_le_mul hrows hslot).trans ?_
    exact le_of_eq (by ac_rfl)
  have hdesc : (descriptor s n).length ≤ D*N^2 := by
    unfold descriptor
    rw [NativeDfsLeaf.Product.pair_size]
    simp only [List.length_replicate,tally]
    dsimp [D]
    rw [Nat.add_mul]
    have hp := nN.trans nsq
    omega
  have hcap : b.cap ≤ K*N^2 := by
    change 2*(descriptor s n).length+2+(2*s.width+2+max k 3) ≤ _
    dsimp [K]
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hB := Nat.mul_le_mul_left (max k 3) osq
    have hW := (Nat.mul_le_mul_left U nsq)
    omega
  refine ⟨he,hv,hwidth,hdesc,hcap,?_⟩
  change edges q+1+(raw.g.V+raw.g.H+(descriptor s n).length)+1 ≤ _
  have he2 := he.trans (Nat.mul_le_mul_left (4*k+1) nsq)
  have hv2 := hv.trans (Nat.mul_le_mul_left V nsq)
  calc
    _ ≤ ((4*k+1)*N^2)+1+(V*N^2+D*N^2)+1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right he2 1)
        (Nat.add_le_add hv2 hdesc)) 1
    _ ≤ ((4*k+1)*N^2)+N^2+(V*N^2+D*N^2)+N^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left osq _) (Nat.le_refl _)) osq
    _ = _ := by ring

theorem raw_length_bound (raw : Raw.Input) (N E V D : Nat)
    (positive : 1 ≤ N) (he : raw.g.E ≤ E*N) (hv : raw.g.V+raw.g.H ≤ V*N)
    (hp : raw.g.p ≤ N) (hl : raw.g.ell ≤ N)
    (hd : raw.g.descriptor.length ≤ D*N^2) :
    raw.source.length ≤ (20*(E+V+1)+10+2*E*(V+2)+D+2)*N^2 := by
  let U := E+V+1
  have nsq : N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N positive
  have osq : 1 ≤ N^2 := positive.trans nsq
  have eU : E*N ≤ U*N := by apply Nat.mul_le_mul_right; dsimp [U]; omega
  have vU : V*N ≤ U*N := by apply Nat.mul_le_mul_right; dsimp [U]; omega
  have nU : N ≤ U*N := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right N (show 1 ≤ U by dsimp [U]; omega)
  have hfields : (Files.tuple raw.numbers).length ≤ 5*(2*(U*N)+1) := by
    apply NativeDfsActive.Storage.tuple_cap
    intro i
    fin_cases i
    · exact he.trans eU
    · exact (Nat.le_add_right ..).trans (hv.trans vU)
    · exact (Nat.le_add_left ..).trans (hv.trans vU)
    · exact hp.trans nU
    · exact hl.trans nU
  have hr : raw.g.graph.raw.length ≤ E*(V+2)*N^2 := by
    change (NativeGraphTrial.rawEdges raw.g.x raw.g.y raw.g.Y raw.g.X).length ≤ _
    rw [NativeGraphTrial.raw_size,pow_two]
    have hx := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=raw.g.V))
    have hy := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=raw.g.H))
    have hw : raw.g.V.size+raw.g.H.size+2 ≤ (V+2)*N := by
      have aa := Nat.mul_le_mul_left 2 positive
      simp only [Nat.add_mul, Nat.mul_one] at *
      omega
    refine (Nat.mul_le_mul he hw).trans ?_
    exact le_of_eq (by ac_rfl)
  unfold Raw.Input.source Raw.Input.payload
  rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size]
  have hlo := Nat.mul_le_mul_left U nsq
  calc
    _ ≤ 20*(U*N^2)+10*N^2+2*(E*(V+2)*N^2)+D*N^2+2*N^2 := by omega
    _ = _ := by dsimp only [U]; ring

theorem raw_source_budget (k : Nat) :
    ∃ P : Nat, ∀ {n : Nat} {F : Formula (Fin n)} (cs : List F) (hd : cs.Nodup)
      (hc : ∀ C, C ∈ cs) (hn : 0<n) (hk : ∀ C : F, C.val.card ≤ k),
      let q := input cs hd hc hn
      let kind := emittedKind cs
      let a := concrete_arity_guard cs hd hc hn k hk
      let raw := countingJob q (descriptor (nativeShape q kind (max k 3) a) n) kind
      raw.source.length ≤ P*(n+cs.length+1)^2 := by
  let E := 4*k+1
  let V := 4*k+4
  let W := 7*V+24*E+1
  let D := 3+V*2^(max k 3)*(W+max k 3+1)
  refine ⟨20*(E+V+1)+10+2*E*(V+2)+D+2,?_⟩
  intro n F cs hd hc hn hk q kind a raw
  obtain ⟨he,hv,_,hdesc,_,_⟩ := concrete_bounds cs hd hc hn k hk
  apply raw_length_bound raw (n+cs.length+1) E V D (by omega) he hv _ _ hdesc
  · change n+1 ≤ _
    omega
  · change 1 ≤ _
    omega

#print axioms rows_length
#print axioms clauses_card
#print axioms concrete_bounds
#print axioms raw_length_bound
#print axioms raw_source_budget
end
end SharpETH.Fixed.DescriptorBudget


