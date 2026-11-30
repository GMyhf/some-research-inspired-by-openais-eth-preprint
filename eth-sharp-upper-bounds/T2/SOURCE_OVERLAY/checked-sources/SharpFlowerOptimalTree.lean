import SharpFlowerOptimalWalk
import SharpSchedule

namespace ETHSharpOuter.SparseDfs
open Paper7.MainSparse
local notation "OWalk" => Paper7.MainUniform.SparseOrder.Walk
open Paper7.CapacityPatternsFinite
open scoped BigOperators

def optimalScale (n : ℕ) : ℕ := Nat.clog 2 n
def optimalParameter (k n : ℕ) : ℕ := Paper7.MainSparse.parameter k (ETHSharpOuter.dyadicIndex (optimalScale n))

inductive OptimalTree {V : Type} [DecidableEq V] (M : ℕ) : Form V → Paper7.MainSparse.Tree V → Prop
  | leaf (F) (terminal : ∀ c H, ¬violation F M c H) : OptimalTree M F (.leaf F)
  | fork {F p l r} (ok : Optimal F M p)
      (left : OptimalTree M (child F p false) l)
      (right : OptimalTree M (child F p true) r) : OptimalTree M F (.branch l r)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem OptimalTree.weighted {M : ℕ} {F : Form V} {T : Paper7.MainSparse.Tree V}
    (run : OptimalTree M F T) (w : (V→Bool)→ℕ) :
    (T.leaves.map (fun G=>weight G w)).sum=weight F w := by
  induction run with
  | leaf=>simp [Paper7.MainSparse.Tree.leaves]
  | @fork F p l r ok left right ihl ihr =>
    simp only [Paper7.MainSparse.Tree.leaves,List.map_append,List.sum_append,ihl,ihr,left_eq,right_eq]
    exact (weighted_partition F p.1 p.2 w).symm

omit [Fintype V] in
theorem OptimalTree.path {M : ℕ} {initial F : Form V} {T : Paper7.MainSparse.Tree V}
    (tree : OptimalTree M F T) {es B} (walk : OWalk initial M es F B)
    (s : List Bool) (hs : s∈T.paths) :
    ∃ more G A, OWalk initial M (more++es) G A ∧ more.map Event.side=s.reverse := by
  induction tree generalizing es B s with
  | leaf F _ =>
    have eq : s=[] := by simpa [Paper7.MainSparse.Tree.paths] using hs
    subst s
    exact ⟨[],F,B,walk,rfl⟩
  | @fork F p l r ok left right ihl ihr =>
    simp only [Paper7.MainSparse.Tree.paths,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hs
    rcases hs with rfl|⟨rest,mem,rfl⟩|⟨rest,mem,rfl⟩
    · exact ⟨[],F,B,walk,rfl⟩
    · obtain ⟨more,G,A,cert,path⟩ := ihl (.step walk ok false) rest mem
      exact ⟨more++[record F p false],G,A,by simpa using cert,by simp [path,record]⟩
    · obtain ⟨more,G,A,cert,path⟩ := ihr (.step walk ok true) rest mem
      exact ⟨more++[record F p true],G,A,by simpa using cert,by simp [path,record]⟩

theorem OptimalTree.path_budget {M k : ℕ} {F : Form V} {T : Paper7.MainSparse.Tree V} (run : OptimalTree M F T)
    (anti : antichain F) (safe : clean F) (width : widthAtMost F k) (m : 2≤M)
    (s : List Bool) (mem : s∈T.paths) :
    s.length≤depthConstant k M*Fintype.card V ∧
      M*s.countP id≤rareConstant k*Fintype.card V := by
  obtain ⟨more,G,A,walk,code⟩ := run.path (Paper7.MainUniform.SparseOrder.Walk.start (initial:=F) (M:=M)) s mem
  have walk_ : OWalk F M more G A := by simpa using walk
  have d := walk_.depth_bound anti safe width m
  have r := walk_.rare_bound anti safe width m
  have len := congrArg List.length code
  simp only [List.length_map,List.length_reverse] at len
  have cnt := congrArg (List.countP id) code
  simp only [List.countP_map,List.countP_reverse,Function.id_comp] at cnt
  exact ⟨by simpa [len] using d,by simpa [rare,cnt] using r⟩

/-- Sharp executable-choice tree bound is uniform across ties. It makes
no identification with the tree obtained from Mathlib's chosen pick. -/
theorem OptimalTree.sharp {F : Form V} {T : Paper7.MainSparse.Tree V} (k : ℕ) (k2 : 2≤k)
    (anti : antichain F) (safe : clean F) (width : widthAtMost F k)
    (run : OptimalTree (optimalParameter k (Fintype.card V)) F T) :
    let n:=Fintype.card V
    let M:=optimalParameter k n
    T.nodes≤4*(depthConstant k M*n+1)*2^(n/ETHSharpOuter.quota (optimalScale n)) := by
  let n := Fintype.card V
  let t := ETHSharpOuter.dyadicIndex (optimalScale n)
  let M := parameter k t
  let C := depthConstant k M
  let G := rareConstant k
  let L := G*n/M
  let H := Nat.clog 2 (4*C*M)
  dsimp only
  obtain ⟨m,g,test⟩ := parameter_test k t
  obtain ⟨c0,g0⟩ := constants_positive k M k2
  have vol := finite_volume C G n M c0 g0 (by omega) g
  have cost := nodes_code_bound T (C*n) L (fun x hx=>by
    have h:=run.path_budget anti safe width m x hx
    exact ⟨h.1,(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using h.2)⟩)
  have l : L*M≤G*n := Nat.div_mul_le_self ..
  have bits : H*L≤n/2^t := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<M)
    calc
      _ = (H*2^t)*(L*M) := by ring
      _ ≤ H*2^t*(G*n) := Nat.mul_le_mul_left _ l
      _ = (G*H*2^t)*n := by ring
      _ ≤ M*n := Nat.mul_le_mul_right _ test
      _ = n*M := by ring
  have bnd : (4*C*M)^L≤2^(n/2^t) := by
    calc
      _ ≤ (2^H)^L := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _
      _ = 2^(H*L) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) bits
  change T.nodes ≤ 4*(C*n+1)*2^(n/ETHSharpOuter.quota (optimalScale n))
  calc
    T.nodes ≤ (C*n+1)*(4*(4*C*M)^L) := cost.trans (Nat.mul_le_mul_left _ vol)
    _ = 4*(C*n+1)*(4*C*M)^L := by ring
    _ ≤ 4*(C*n+1)*2^(n/2^t) := Nat.mul_le_mul_left _ bnd
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (ETHSharpOuter.sharp_integer_exponent n (optimalScale n)))

/-- An actual path reaching zero fuel at the verified cap is necessarily terminal. -/
theorem saturated_terminal {k M : ℕ} {initial F B : Form V} {es}
    (anti : antichain initial) (safe : clean initial) (width : widthAtMost initial k)
    (m : 2 ≤ M) (walk : OWalk initial M es F B)
    (cap : depthConstant k M * Fintype.card V ≤ es.length) :
    ∀ c H, ¬violation F M c H := by
  intro c H bad
  have m0 : 0<M := by omega
  cases e : pick F M with
  | none => exact no_violation F m0 e c H bad
  | some p =>
    have d := (Paper7.MainUniform.SparseOrder.Walk.step walk (pick_optimal F m0 p e) false).depth_bound anti safe width m
    simp only [List.length_cons] at d
    omega

#print axioms saturated_terminal
#print axioms OptimalTree.sharp
end ETHSharpOuter.SparseDfs



