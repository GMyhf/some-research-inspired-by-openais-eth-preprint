import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace SharpETH.Fixed
open scoped Classical
noncomputable section

variable {W : Type*}

/-- A deterministic equality tree with ell external ports and max(ell-3,0)
internal wires, written as the actual list of scopes of its local tensors. -/
def chainScopes : List W → List W → List (List W)
  | ext, [] => [ext]
  | x::y::ext, w::ws => [x,y,w] :: chainScopes (w::ext) ws
  | _, _::_ => []

def constantOn (x : W → Bool) (ws : List W) (b : Bool) : Prop :=
  ∀ w ∈ ws, x w=b

def equalScalars (x : W → Bool) (scopes : List (List W)) : Prop :=
  ∀ s∈scopes, ∃ b, constantOn x s b

private theorem local_cons {x : W → Bool} {s : List W} {ss : List (List W)} :
    equalScalars x (s::ss) ↔ (∃ b, constantOn x s b) ∧ equalScalars x ss := by
  unfold equalScalars
  simp only [List.mem_cons]
  constructor
  · intro h
    exact ⟨h s (Or.inl rfl),fun q hq=>h q (Or.inr hq)⟩
  · rintro ⟨h,hs⟩ q (rfl | hq)
    · exact h
    · exact hs q hq

private theorem constantOn_cons {x : W→Bool} {w : W} {ws : List W} {b : Bool} :
    constantOn x (w::ws) b ↔ x w=b ∧ constantOn x ws b := by
  unfold constantOn
  simp only [List.mem_cons]
  constructor
  · intro h
    exact ⟨h w (Or.inl rfl),fun q hq=>h q (Or.inr hq)⟩
  · rintro ⟨h,hs⟩ q (rfl | hq)
    · exact h
    · exact hs q hq

/-- All gadgets enforce exactly one common bit on their actual ports;
including internal wires is essential to parsimony. -/
theorem chain_exact (x : W→Bool) (ext links : List W) (h : links.length=ext.length-3) :
    equalScalars x (chainScopes ext links) ↔
      ∃ b, constantOn x ext b ∧ constantOn x links b := by
  induction links generalizing ext with
  | nil =>
    simp [chainScopes, equalScalars, constantOn]
  | cons w ws ih =>
    cases ext with
    | nil => simp at h
    | cons a ext =>
      cases ext with
      | nil => simp at h
      | cons b ext =>
        have h' : ws.length=(w::ext).length-3 := by simp only [List.length_cons] at h ⊢; omega
        rw [chainScopes,local_cons,ih (w::ext) h']
        simp only [constantOn_cons]
        constructor
        · rintro ⟨⟨v,ha,hb,hw,_⟩, u,⟨hwu,hrest⟩,hli⟩
          have huv : u=v := hwu.symm.trans hw
          exact ⟨u,⟨ha.trans huv.symm,hb.trans huv.symm,hrest⟩,hwu,hli⟩
        · rintro ⟨u,⟨ha,hb,he⟩,hw,hli⟩
          refine ⟨⟨u,ha,hb,hw,?_⟩,u,⟨hw,he⟩,hli⟩
          simp [constantOn]

/-- The actual emitted scopes are at most ternary. Every nonterminal
scope is ternary even when one variable has arbitrarily many occurrences. -/
theorem chain_degree (ext links : List W) (h : links.length=ext.length-3) :
    ∀ s∈chainScopes ext links, s.length≤3 := by
  induction links generalizing ext with
  | nil =>
    intro s hs
    simp only [chainScopes,List.mem_singleton] at hs
    subst s
    simpa using (show ext.length≤3 by simp only [List.length_nil] at h; omega)
  | cons w ws ih =>
    cases ext with
    | nil => simp at h
    | cons a ext =>
      cases ext with
      | nil => simp at h
      | cons b ext =>
        have h' : ws.length=(w::ext).length-3 := by simp only [List.length_cons] at h ⊢; omega
        intro s hs
        simp only [chainScopes,List.mem_cons] at hs
        rcases hs with rfl | hs
        · simp
        · exact ih (w::ext) h' s hs

theorem chain_vertices (ext links : List W) (h : links.length=ext.length-3) :
    (chainScopes ext links).length=links.length+1 := by
  induction links generalizing ext with
  | nil => simp [chainScopes]
  | cons w ws ih =>
    cases ext with
    | nil => simp at h
    | cons a ext =>
      cases ext with
      | nil => simp at h
      | cons b ext =>
        have h' : ws.length=(w::ext).length-3 := by simp only [List.length_cons] at h ⊢; omega
        simp only [chainScopes,List.length_cons,ih (w::ext) h']

/-- At the equality end of a wire, each external port appears once and
each internal wire appears twice, including multiplicities of the given labels. -/
theorem chain_port_multiplicities [DecidableEq W] (ext links : List W)
    (h : links.length=ext.length-3) (p : W) :
    (chainScopes ext links).flatten.count p=ext.count p+2*links.count p := by
  induction links generalizing ext with
  | nil => simp [chainScopes]
  | cons w ws ih =>
    cases ext with
    | nil => simp at h
    | cons a ext =>
      cases ext with
      | nil => simp at h
      | cons b ext =>
        have h' : ws.length=(w::ext).length-3 := by simp only [List.length_cons] at h ⊢; omega
        simp only [chainScopes,List.flatten_cons,List.count_append,ih (w::ext) h',
          List.count_cons,List.count_nil]
        omega

/-- Subdivision replaces each edge with two indexed halves. The new factor
requires them to agree and gives a unique extension of every old assignment. -/
def splitAssignments (ok : (W→Bool)→Prop) :
    {x : (W × Bool→Bool) // (∀ i, x (i,false)=x (i,true)) ∧ ok (fun i => x (i,false))} ≃
      {x : (W→Bool) // ok x} where
  toFun x := ⟨fun i=>x.val (i,false), x.property.2⟩
  invFun x := ⟨fun p=>x.val p.1,⟨fun i=>rfl,x.property⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext e
    obtain ⟨i,b⟩ := e
    cases b
    · rfl
    · exact x.property.1 i
  right_inv := fun _ => rfl

theorem subdivided_count [Fintype W] (ok : (W→Bool)→Prop) :
    Fintype.card {x : (W × Bool→Bool) // (∀ i, x (i,false)=x (i,true)) ∧ ok (fun i => x (i,false))} =
    Fintype.card {x : (W→Bool) // ok x} :=
  Fintype.card_congr (splitAssignments ok)

theorem subdivided_wires [Fintype W] : Fintype.card (W × Bool)=2*Fintype.card W := by
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem fixed_wire_bound (k m occurrences internal : ℕ)
    (ho : occurrences≤k*m) (hi : internal≤occurrences) :
    2*(occurrences+internal)≤4*k*m := by rw [Nat.mul_assoc 4 k m]; omega

/-- Lifting to any legitimate working precision avoids assuming edge count
comparable to the number of declared variables. The exact count fits at
n+1 bits and also at every larger working width. -/
theorem canonical_residue (n p count : ℕ) (hp : n+1≤p) (hc : count≤2^n) :
    (count : ZMod (2^p)).val=count := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact hc.trans_lt
    ((show 2^n<2^(n+1) by rw [pow_succ]; have h := Nat.two_pow_pos n; omega).trans_le
      (Nat.pow_le_pow_right (by decide) hp))

theorem restore_unused_residue (n p u active : ℕ) (hp : n+1≤p) (hu : u≤n)
    (ha : active≤2^(n-u)) :
    ((active : ZMod (2^p)) * ((2^u : ℕ) : ZMod (2^p))).val=active*2^u := by
  rw [←Nat.cast_mul]
  apply canonical_residue n p _ hp
  calc
    _ ≤ 2^(n-u)*2^u := Nat.mul_le_mul_right _ ha
    _ = 2^n := by rw [←pow_add,Nat.sub_add_cancel hu]

/-- Neutral wires are each fixed to false, so they have one extension and
provide honest graph size for the source precision condition. -/
def padAssignments (p : ℕ) (ok : (W→Bool)→Prop) :
    {x : (W ⊕ Fin p→Bool) // (∀ i : Fin p, x (.inr i)=false) ∧ ok (fun i=>x (.inl i))} ≃
      {x : (W→Bool) // ok x} where
  toFun x := ⟨fun i=>x.val (.inl i), x.property.2⟩
  invFun x := ⟨Sum.elim x.val (fun _=>false),⟨fun i=>rfl,x.property⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (x.property.1 j).symm
  right_inv := fun x=>rfl

theorem padding_count [Fintype W] (p : ℕ) (ok : (W→Bool)→Prop) :
    Fintype.card {x : (W ⊕ Fin p→Bool) // (∀ i : Fin p, x (.inr i)=false) ∧ ok (fun i=>x (.inl i))} =
    Fintype.card {x : (W→Bool) // ok x} :=
  Fintype.card_congr (padAssignments p ok)

theorem padded_source_precision [Fintype W] (n : ℕ) :
    n+1≤Fintype.card (W ⊕ Fin n)+1 := by
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

theorem padded_wire_bound (k m n E : ℕ) (hE : E≤4*k*m) :
    E+n≤(4*k+1)*(n+m+1) := by
  calc
    _ ≤ 4*k*m+n := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (4*k*n)]

#print axioms chain_exact
#print axioms chain_degree
#print axioms chain_vertices
#print axioms chain_port_multiplicities
#print axioms subdivided_count
#print axioms subdivided_wires
#print axioms fixed_wire_bound
#print axioms canonical_residue
#print axioms restore_unused_residue
#print axioms padding_count
#print axioms padded_source_precision
#print axioms padded_wire_bound
end
end SharpETH.Fixed
