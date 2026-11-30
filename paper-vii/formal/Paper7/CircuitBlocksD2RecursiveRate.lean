import Paper7.CircuitBlocksD2OriginalRate
import Paper7.CircuitBlocksD2DescriptionSize

/-! Instantiate the exact D2 prime driver with any genuinely bounded run
of the original seven-field D1 machine. Per-root query construction, local
height handling and returning the full jet are charged once per invocation. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- This is the source family submitted by D2. The weak bounds on recursive
children alone do not identify the original edge scale or initial precision. -/
structure ActualRoot (h:Direct.Problem):Prop where
  limits:History.RootBounds h.g 1
  scale:h.g.s=max 1 h.g.E
  precision:h.g.p=h.g.E+1
  left:∀i,Fintype.card {j:Fin h.g.E//h.g.x j=i}≤h.g.delta
  right:∀i,Fintype.card {j:Fin h.g.E//h.g.y j=i}≤h.g.delta

theorem actual_root (z:Task) (f:Entry z.g):ActualRoot (problem z f):=by
  refine ⟨root_bounds z,rfl,rfl,?_,?_⟩
  · intro i;change Fintype.card {j:Fin z.g.E//z.g.x j=i}≤degree z.g
    rw [fiber];exact (extent z.g.x i).trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
  · intro i;change Fintype.card {j:Fin z.g.E//z.g.y j=i}≤degree z.g
    rw [fiber];exact (extent z.g.y i).trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..))

def RootRate (L:Decider) (l:Fin L.k) (D:Decider) (d:Fin D.k) (A e c:ℕ) (C:ℝ):Prop:=
  ∀(h:Direct.Problem) (T W:ℕ),ActualRoot h→h.valid L l T W→
    let P:=A*(h.source.length+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee h.g.E h.g.delta) ∧
      FileCall.Returns D d (Fields.word h.source) (Fields.word h.answer) t (P+c*W)

private theorem overhead {u t h a l T:ℕ} {F:ℝ} (large:1≤F) (pre:u≤h+1+t)
    (main:(t:ℝ)≤(a:ℝ)*(1+((l+T:ℕ):ℝ))*F):
    (u:ℝ)≤((h+1+a*(1+l):ℕ):ℝ)*(1+(T:ℝ))*F:=by
  have full:1+(l+T)≤(1+l)*(1+T):=by nlinarith only [Nat.zero_le (l*T)]
  have norm:(1:ℝ)+((l+T:ℕ):ℝ)≤(1+(l:ℝ))*(1+(T:ℝ)):=by exact_mod_cast full
  have cap:0≤1+(T:ℝ):=add_nonneg zero_le_one (Nat.cast_nonneg _)
  have fixed:(h:ℝ)+1≤((h:ℝ)+1)*(1+(T:ℝ))*F:=by
    have h0:0≤(h:ℝ)+1:=add_nonneg (Nat.cast_nonneg _) zero_le_one
    have h1:(h:ℝ)+1≤((h:ℝ)+1)*(1+(T:ℝ)):=le_mul_of_one_le_right h0 (by linarith [Nat.cast_nonneg (α:=ℝ) T])
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg h0 cap) large)
  have more:=main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _)) (zero_le_one.trans large))
  have before:(u:ℝ)≤(h:ℝ)+1+(t:ℝ):=by exact_mod_cast pre
  apply before.trans;apply (add_le_add fixed more).trans_eq
  push_cast;ring

theorem actual_graph (z:Task) (f:Entry z.g):(problem z f).g=graph z:=rfl
theorem actual_file (z:Task) (f:Entry z.g):(problem z f).source=(graph z).source:=rfl

attribute [local irreducible] NativeIntegerMonomial.residue coefficient problem NativeDfsActive.Direct.Problem.valid NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns
set_option maxHeartbeats 400000 in
theorem prime_rate (L:Decider) (l:Fin L.k) (D:Decider) (d:Fin D.k) (A e c:ℕ) (C:ℝ)
    (C0:0≤C) (tree:RootRate L l D d A e c C) (B b:ℕ):
    ∃Z:Decider,∃o:Fin Z.k,∃K k:ℕ,∀(z:Task) (f:Entry z.g) (_prime:z.q.Prime) (height T W:ℕ),
      let H:=B*((source z).length+height+1)^b
      (problem z f).valid L l (H+T) (H+W)→
      let P:=K*((source z).length+height+1)^k
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee z.g.E (degree z.g)) ∧
        FileCall.Returns Z o (Fields.word (source z)) (Fields.word (Batch.littleReply (value z.g f) z.q)) t (P+c*W):=by
  obtain ⟨Z,o,J,j,send⟩:=prime_root D d
  obtain ⟨G,m,size_⟩:=original.computes.size_bound
  let leaf:=fun n=>B*(n+1)^b;let engine:=fun n=>A*(G*(n+1)^m+1)^e
  let prepare:=fun n=>J*(n+1)^j
  have poly:PolyBound (fun n=>prepare n+1+engine n*(1+leaf n)+engine n+c*leaf n):=by
    dsimp only [leaf,engine,prepare];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,bill⟩:=poly;refine ⟨Z,o,K,k,?_⟩
  intro z f prime height T W;dsimp only;intro vertices
  let h:=problem z f;let n:=(source z).length+height
  let P:=K*(n+1)^k;let H:=leaf n;let Q:=J*((source z).length+1)^j;let R:=A*(h.source.length+1)^e
  let F:ℝ:=(2:ℝ)^(C*CircuitBlocks.fee z.g.E (degree z.g))
  have ge:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg C0 (CircuitBlocks.fee_nonneg ..))
  have big:(source z).length≤n:=Nat.le_add_right ..
  have hg:h.g=graph z:=actual_graph z f
  have hs:h.source.length≤G*(n+1)^m:=by
    rw [show h.source=(graph z).source from actual_file z f]
    exact (size_ z).trans (Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right big _) _))
  have rc:R≤engine n:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right hs _) _)
  have qc:Q≤prepare n:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right big _) _)
  have total:=bill n;change prepare n+1+engine n*(1+H)+engine n+c*H≤P at total
  have fit:Q+1+R*(1+H)≤P:=by have p:=Nat.mul_le_mul_right (1+H) rc;omega
  have sp:max Q (R+c*(H+W))≤P+c*W:=by rw [Nat.mul_add];omega
  obtain ⟨t,ht,run_⟩:=tree h (H+T) (H+W) (actual_root z f) vertices
  rw [hg] at ht
  change (t:ℝ)≤(R:ℝ)*(1+((H+T:ℕ):ℝ))*F at ht
  obtain ⟨u,hu,ret⟩:=send z f prime t (R+c*(H+W)) run_
  have num:=overhead ge (show u≤Q+1+t from hu) ht
  have ux:(u:ℝ)≤(P:ℝ)*(1+(T:ℝ))*F:=num.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fit) (add_nonneg zero_le_one (Nat.cast_nonneg _))) (zero_le_one.trans ge))
  exact ⟨u,ux,space_mono ret sp⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.actual_root
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.prime_rate

