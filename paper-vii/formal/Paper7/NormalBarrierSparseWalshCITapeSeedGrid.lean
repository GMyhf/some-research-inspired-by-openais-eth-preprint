import Paper7.NormalBarrierSparseWalshCITapeSeedColumn
import Paper7.NormalBarrierSparseWalshCITapeSeedLibrary
import Paper7.MainUniformRecordBatch

/-! Generate a seed's entire projected binary matrix from one original
circuit/cap file and its unary seed ordinal. All three coordinates of
a requested matrix bit are derived by ordinary Euclidean division;
the optional free leading coordinate is dropped explicitly. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery BinaryBasis BinaryModulus TraceSlices Condenser
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

theorem v_eq (w:ℕ):(prepare w).width=w+w%2 := by
  unfold prepare;split
  · rename_i e;simp only [Nat.even_iff.mp e,Nat.add_zero]
  · rename_i o;have ne:w%2≠0:=fun z=>o (Nat.even_iff.mpr z);change w+1=w+w%2;omega

def lane (w:ℕ) (i:Fin w) : Fin (prepare w).width := ⟨i.val+w%2,by rw [v_eq];omega⟩
theorem lane_project (w:ℕ) (i:Fin w) : ∀x:X (prepare w).width,(prepare w).project x i=x (lane w i) := by
  let P:=fun p:Padding w=>∀(x:X p.width) (r:Fin p.width),r.val=i.val+w%2→p.project x i=x r
  have main:P (prepare w):=by
    unfold prepare;split
    · rename_i e;intro x r eq_;change x i=x r;apply congrArg x;apply Fin.ext;rw [Nat.even_iff.mp e,Nat.add_zero] at eq_;exact eq_.symm
    · rename_i e;intro x r eq_;change x i.succ=x r;apply congrArg x;apply Fin.ext
      have ne:w%2≠0:=fun z=>e (Nat.even_iff.mpr z);change i.val+1=r.val;omega
  intro x;exact main x (lane w i) rfl

theorem collect_bits {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool) (nn:N s n)
    (one:Computes (fun z:Σx,Fin (n x)=>Files.pair (s z.1) (tally z.2.val)) (fun z=>[f z.1 z.2])) :
    Computes s (fun x=>List.ofFn (f x)) := by
  apply (Records.joined_ s n (fun x j=>[f x j]) nn one).congr;intro x
  have eq_:List.ofFn (fun j=>[f x j])=(List.ofFn (f x)).map (fun y=>[y]):=by rw [List.map_ofFn];rfl
  rw [eq_,←List.flatMap_def,List.flatMap_singleton']

def Origin.B (p:Origin) (t:ℕ):=p.m t*p.degree t
theorem Origin.Bpos (p:Origin) (t:ℕ):0<p.B t:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
theorem B_ (t:ℕ) (tp:0<t) : N Origin.source (fun p=>p.B t):=mul (m_ t tp) (degree_ t)
abbrev Seed (t:ℕ) := Σp:Origin,Fin (2^(p.degree t))
def seedCtx {t:ℕ} (z:Seed t) := Files.pair z.1.source (tally z.2.val)
def grid_ {t:ℕ} (z:Seed t) := TapeAffine.grid (fun i j=>(prepare z.1.n).project
  (fun r=>bitColumn (z.1.lib t)[z.2.val] r j) i)
abbrev Coord (t:ℕ) := Σz:Seed t,Fin (z.1.n*z.1.B t)
def coordCtx {t:ℕ} (c:Coord t):=Files.pair (seedCtx c.1) (tally c.2.val)
def Coord.ij {t:ℕ} (z:Coord t) : Fin z.1.1.n×Fin (z.1.1.B t) := finProdFinEquiv.symm z.2
def Coord.js {t:ℕ} (z:Coord t) : Fin (z.1.1.m t)×Fin (z.1.1.degree t) := finProdFinEquiv.symm z.ij.2
def Coord.job {t:ℕ} (z:Coord t) : Column_ :=
  let p:=z.1.1
  ⟨p.predD t,p.g t,p.a t,word _ z.1.2,p.v,p.m t,3^outer p.v,by positivity,p.b t,lane p.n z.ij.1,z.js.1⟩
def Coord.bit_ {t:ℕ} (z:Coord t):=RankReduction.Tape.bit (entry z.job.out z.js.2)

theorem bit_source (t:ℕ) (tp:0<t) : Computes (@coordCtx t) (fun z=>[z.bit_]) := by
  let src:=@coordCtx t
  let p:=fun z:Coord t=>z.1.1
  have all_:Computes src src:=(copy src).computes
  have raw:Computes src (Origin.source∘p):=all_.first.first
  have ix:N src (fun z=>z.2.val):=all_.second
  have v:=raw.then_ (padded_.reindex p)
  have n:=raw.then_ (width_.reindex p)
  have m:=raw.then_ ((m_ t tp).reindex p)
  have d:=raw.then_ ((degree_ t).reindex p)
  have b:=raw.then_ ((b_ t).reindex p)
  have B:=mul m d
  have ri:N src (fun z=>z.ij.1.val):=quot ix B (fun z=>(p z).Bpos t)
  have rj:N src (fun z=>z.ij.2.val):=rem_ ix B (fun z=>(p z).Bpos t)
  have ci:N src (fun z=>z.js.1.val):=quot rj d (fun _=>Nat.succ_pos _)
  have cj:N src (fun z=>z.js.2.val):=rem_ rj d (fun _=>Nat.succ_pos _)
  have g:=raw.then_ ((modulus_ t).reindex p)
  have a:=raw.then_ ((noncube_ t).reindex p)
  have shift:=rem_ n (const src 2) (fun _=>Nat.zero_lt_succ 1)
  have seed:=numbered_file src (fun z=>(p z).degree t) (fun z=>z.1.2) d all_.first.second
  have coeff:=column_file src Coord.job g a seed (raw.then_ (original_outer.reindex p)) v b (plus ri shift) ci
  exact FilterRank.bit_ src (fun z=>(p z).degree t) (fun z i=>RankReduction.Tape.bit (entry z.job.out i)) (fun z=>z.js.2) coeff cj

set_option maxHeartbeats 1200000 in
theorem grid_source (t:ℕ) (tp:0<t):Computes (@seedCtx t) grid_ := by
  let n:=fun z:Seed t=>z.1.n*z.1.B t
  let f:=fun (z:Seed t) (j:Fin (n z))=>Coord.bit_ (t:=t) ⟨z,j⟩
  have raw:Computes (@seedCtx t) (Origin.source∘Sigma.fst):=(copy (@seedCtx t)).computes.first
  have size:=mul (raw.then_ (width_.reindex Sigma.fst)) (raw.then_ ((B_ t tp).reindex Sigma.fst))
  apply (collect_bits (@seedCtx t) n f size (bit_source t tp)).congr;intro z
  apply congrArg List.ofFn;funext j
  let u:=finProdFinEquiv.symm j
  have proj:=lane_project z.1.n u.1 (fun r=>bitColumn ((z.1.lib t)[z.2.val]) r u.2)
  change RankReduction.Tape.bit _=RankReduction.Tape.bit ((prepare z.1.n).project _ u.1)
  apply congrArg RankReduction.Tape.bit
  apply Eq.trans _ proj.symm
  simp only [Origin.lib,library_,Vector.getElem_ofFn,bitColumn,Condenser.cell,blocks]
  rfl

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.grid_source

