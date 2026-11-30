import Paper7.AlgebraProbeRecovery

/-! A reply contains a single chosen source geometry and its complete
words at retained roots. A correct reply is certified exactly by those
coordinate words. -/
noncomputable section
namespace Paper7.GlobalLayout.Relation
open NativeShadow NativeNetwork NativePackets NativeProbes NativeMesh NativeBudget NativeCongruence ProbeBits
open scoped Classical BigOperators
variable {A S R I:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R]
variable {N:Net A}
structure Reply (S:Type) [CommRing S] (N:Net A) (p:ℕ) where
  g:Frozen S N
  samples:(t:g.Point)→g.Probe→NativeWords.Word A (g.index p t+1)
def Legal (D:Order S A R) (p:ℕ) (z:Reply S N p):Prop:=∀t j,z.samples t j=ProbeAccess.word D z.g p t j
def report (D:Order S A R) (p:ℕ) (g:Frozen S N):Reply S N p:=⟨g,ProbeAccess.word D g p⟩
theorem legal_report (D:Order S A R) (p:ℕ) (g:Frozen S N):Legal D p (report D p g):=fun _ _=>rfl

omit [CommRing A] in
theorem retained (g:Frozen S N) (t:g.Point):0<count (height (wires g.F.P) g.u) t:=by
  have h:=height_budget (M:=wires g.F.P) g.hu
  have hpos:0<height (wires g.F.P) g.u:=by by_contra! z;have zz:=Nat.eq_zero_of_le_zero z;rw [zz,zero_mul] at h;have:=g.positive;omega
  exact Nat.mul_pos hpos (Nat.sub_pos_of_lt t.property.2)

variable [Fintype I] [Algebra TruncatedProbeMenu.Base A] (b:Module.Basis I TruncatedProbeMenu.Base A)
def digits (p:ℕ) (z:Reply S N p):ProbeAccess.Answers (I:=I) z.g p 0:=
    fun t j i=>read (coord b _ i (z.samples t j)) 0
def decode (D:Order S A R) (p:ℕ) (z:Reply S N p):R:=ProbeAccess.recover b D z.g p 0 (digits b p z)
theorem correct (D:Order S A R) (p:ℕ) (z:Reply S N p) (h:Legal D p z):
    Close D.embed (p+1) (decode b D p z) (D.embed (contraction N)):=by
  have eq:digits b p z=ProbeAccess.asked b D z.g p 0:=by funext t j i q;unfold digits ProbeAccess.asked;rw [h]
  rw [decode,eq]
  exact ProbeAccess.recovered b D z.g p 0 (fun _=>Nat.zero_le _) (fun _ _=>by simp)

def projection (p:ℕ) (i:I):A→+ProbeBits.W p:=(coord b p i).comp (NativeWords.reduce A p).toAddMonoidHom
def witness (D:Order S A R) (g:Frozen S N) (p:ℕ) (t:g.Point) (j:g.Probe) (i:I):=
  ProbeBits.witness g.F.P (projection b (g.index p t+1) i) (leftValue g.F) (rightValue g.F)
      (weights g.F.P t.val (D.coeff (g.probes t j)))
theorem counted (D:Order S A R) (p:ℕ) (g:Frozen S N) (t:g.Point) (j:g.Probe) (i:I):
    (Fintype.card (Accept (witness b D g p t j i)):ProbeBits.W (g.index p t+1))=
        coord b _ i ((report D p g).samples t j):=by
  rw [witness,ProbeBits.complete_count]
  change _=coord b _ i (NativeWords.reduce A _ ((localPoly g.F t).eval _));rw [local_eval];rfl

omit [Algebra TruncatedProbeMenu.Base A] in
theorem address_bound (p U:ℕ) (z:Reply S N p) (h:∀t:z.g.Point,z.g.index p t+1≤U):
    Fintype.card (ProbeAccess.Address (I:=I) z.g p 0)≤2^(z.g.a+1)*(wires z.g.F.P*(2^(z.g.a+1)-1)+1)*Fintype.card I*U:=
  ProbeAccess.query_count z.g p 0 U h
end Paper7.GlobalLayout.Relation
#print axioms Paper7.GlobalLayout.Relation.correct
#print axioms Paper7.GlobalLayout.Relation.counted
