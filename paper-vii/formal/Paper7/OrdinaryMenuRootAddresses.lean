import Paper7.GlobalLayoutCatalogWriter
import Paper7.OrdinaryMenuRootPoints
import Paper7.OrdinaryMenuSigmaFiles

/-! High digits form a consecutive interval on each retained point.
The one-dimensional address is a prefix sum of per-point block sizes,
followed by the real probe, power-basis coordinate and high digit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuDecode NativeBudget
open NativePublicNumbers PermissionModulusSchedule NativeDfsLeaf
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
def cutoff_(j:RootJob δ):ℕ:=j.l.M/16
def fieldN(j:RootJob δ):ℕ:=degree j.l.scale
def high(q:Place (δ:=δ) three):ℕ:=nominal three q-cutoff_ q.1
def slotsAt(q:Place (δ:=δ) three):ℕ:=probes three q*fieldN q.1*high three q
def per(j:RootJob δ)(i:Fin (many three j)):=slotsAt three ⟨j,i⟩
def volume(j:RootJob δ):ℕ:=∑i,per three j i
abbrev Serial:=At (volume (δ:=δ) three)
def serial:=indexed (raw (δ:=δ)) (volume three)
abbrev Group:=At (slotsAt (δ:=δ) three)
def groupSrc:=indexed (pointFile (δ:=δ) three) (slotsAt three)
def blockOf(z:Serial three):Group three:=
  let a:=SigmaFiles.unpack (many three) (per three) z
  ⟨⟨z.1,a.1⟩,a.2⟩
def localPair(q:Group (δ:=δ) three):Fin (probes three q.1*fieldN q.1.1)×Fin (high three q.1):=
  finProdFinEquiv.symm q.2
def rowPair(q:Group (δ:=δ) three):Fin (probes three q.1)×Fin (fieldN q.1.1):=
  finProdFinEquiv.symm (localPair three q).1
def activeProbe(q:Group (δ:=δ) three):SiteProbe three:=⟨q.1,(rowPair three q).1⟩
def hit(q:Group (δ:=δ) three):Native.Bounded.Ask δ:=
  let t:=sample_ three (activeProbe three q)
  let H:=(localPair three q).2
  ⟨⟨t,⟨0,Nat.zero_lt_succ 0⟩,(rowPair three q).2⟩,⟨H.val+cutoff_ q.1.1,by
    have u:=H.isLt;change H.val<nominal three q.1-cutoff_ q.1.1 at u
    change H.val+cutoff_ q.1.1<nominal three q.1;omega⟩⟩
def demand(z:Serial (δ:=δ) three):=hit three (blockOf three z)
def requests(j:RootJob δ):List (Native.Bounded.Ask δ):=List.ofFn (fun i=>demand three ⟨j,i⟩)

theorem headroom(j:RootJob δ):2≤j.l.scale:=by
  have h:=j.l.pos;change 0<2*(lam j.l.p/131072) at h
  exact Nat.le_self_pow (by omega :lam j.l.p≠0) 2
theorem field_size:Num (raw (δ:=δ)) fieldN:=by
  have clk:=clock_.reindex (fun j:RootJob δ=>j.l.p)
  apply (Capped.totalize (mul (const raw 4) clk.computes)).congr
  intro j;unfold fieldN degree log_ edges
  rw [Nat.max_eq_right (headroom j),Layout.scale,Nat.clog_pow 2 _ (by decide)]
theorem cutoff_file:Num (raw (δ:=δ)) cutoff_:=
  Capped.totalize (quot (cells.reindex l).computes (const raw 16) (fun _=>by decide))
theorem high_file:Num (pointFile (δ:=δ) three) (high three):=
  Capped.totalize (minus (nominal_file three).computes
    ((copy (pointFile three)).first.then_ (cutoff_file.reindex Sigma.fst)).computes)
theorem slots_file:Num (pointFile (δ:=δ) three) (slotsAt three):=
  Capped.totalize (mul (mul (probes_file three).computes
    ((copy (pointFile three)).first.then_ (field_size.reindex Sigma.fst)).computes) (high_file three).computes)
theorem total_file:Num (raw (δ:=δ)) (volume three):=
  SigmaFiles.total raw (many three) (per three) (cardinal_ three) (slots_file three)
theorem current:Prints (serial (δ:=δ) three) (groupSrc three∘blockOf three):=by
  let S:=serial (δ:=δ) three
  have i:=SigmaFiles.decode raw (many three) (per three) (cardinal_ three) (slots_file three) true
  have k:=SigmaFiles.decode raw (many three) (per three) (cardinal_ three) (slots_file three) false
  exact ((copy S).first.both i).both k
theorem high_positive(q:Group (δ:=δ) three):0<high three q.1:=Nat.zero_lt_of_lt (localPair three q).2.isLt
theorem row_files:Num (groupSrc (δ:=δ) three) (fun q=>(rowPair three q).1.val) ∧
    Num (groupSrc (δ:=δ) three) (fun q=>(rowPair three q).2.val) ∧
    Num (groupSrc (δ:=δ) three) (fun q=>(localPair three q).2.val):=by
  let S:=groupSrc (δ:=δ) three;let s:=copy S
  let H:=(s.first.then_ ((high_file three).reindex Sigma.fst)).computes
  let E:=(s.first.first.then_ (field_size.reindex (fun q:Group three=>q.1.1))).computes
  let pos:=fun q:Group three=>(PermissionModulusSchedule.capacity q.1.1.l.scale).2.2.1
  let v:=quot s.second.computes H (high_positive three)
  exact ⟨Capped.totalize (quot v E pos),Capped.totalize (rem_ v E pos),
    Capped.totalize (rem_ s.second.computes H (high_positive three))⟩
theorem ask_file:Prints (groupSrc (δ:=δ) three) (Native.Bounded.Ask.source∘hit three):=by
  let S:=groupSrc (δ:=δ) three;let s:=copy S
  obtain ⟨probe,idx,bit⟩:=row_files (δ:=δ) three
  have sample:= (s.first.both probe).then_ ((sample_file three).reindex (activeProbe three))
  let cut:=s.first.first.then_ (cutoff_file.reindex (fun q:Group three=>q.1.1))
  exact sample.both (((constant S []).both idx).both (Capped.totalize (plus bit.computes cut.computes)))
theorem queries:Prints (raw (δ:=δ)) (fun j=>FoldFiles.frames ((requests three j).map Native.Bounded.Ask.source)):=by
  apply (GlobalLayout.CatalogWriter.frames (fun (j:RootJob δ) i=>(demand three ⟨j,i⟩).source) (total_file three)
    ((current three).then_ ((ask_file three).reindex (blockOf three)))).congr
  intro j;rw [requests,List.map_ofFn];rfl

theorem count_bound(j:RootJob δ)(W:ℕ)(upper:∀q:Fin (many three j),nominal three ⟨j,q⟩≤W):
    (requests three j).length≤(2*2^widthA three j)*(j.l.M*(2^(widthA three j+1)-1)+1)*fieldN j*W:=by
  have size_:many three j≤2*2^widthA three j:=by
    apply (List.length_filter_le ..).trans
    rw [List.length_finRange,pow_succ']
  let B:=j.l.M*(2^(widthA three j+1)-1)+1
  have local_(i:Fin (many three j)):per three j i≤B*fieldN j*W:=by
    let q:Place three:=⟨j,i⟩
    have h:probes three q=B:=by
      apply ((j.grid three).slots (point three q)).symm.trans
      rw [(j.grid three).wires_eq];rfl
    change probes three q*fieldN j*(nominal three q-cutoff_ j)≤_
    rw [h];exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (upper i))
  rw [requests,List.length_ofFn]
  refine (Finset.sum_le_sum (fun i _=>local_ i)).trans ?_
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  exact (Nat.mul_le_mul_right _ size_).trans_eq (by simp only [B,Nat.mul_assoc])
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.queries
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.count_bound
