import Paper7.MainUniformScopeOriginal
import Paper7.MainSparseWhole

/-! All public dimensions of the scheduled leaf are computed from its
declared physical variable count. The real floor specifying the first
swap character is reduced to integer multiplication, subtraction and
division at positive group and band sizes. -/
noncomputable section
namespace Paper7.MainUniform.Schedule
open NativeDfsControl NativeDfsControl.Files Numbers Labels MainLayout MainSparse
open scoped BigOperators Topology
open Filter

theorem root {α:Type} (s:α→Word) (n:α→ℕ) (num:N s n):N s (fun x=>(n x).sqrt):=by
  let m:=fun x=>n x+1
  let row:=fun z:Σx,Fin (m x)=>pair (s z.1) (tally z.2.val)
  have idx:N row (fun z=>z.2.val):=(copy row).computes.second
  have nn:N row (fun z=>n z.1):=(copy row).computes.first.then_ (num.reindex Sigma.fst)
  have sq:=mul idx idx
  have inc:=plus idx (const row 1)
  have next:=mul inc inc
  have which:=chooseN (lt_ nn sq) (const row 0) (chooseN (lt_ nn next) idx (const row 0))
  let f:=fun (x:α) (v:Fin (m x))=>if v.val=(n x).sqrt then v.val else 0
  have entry:N row (fun z=>f z.1 z.2):=by
    apply which.congr;intro z;dsimp only [f];simp only [decide_eq_true_eq,←Nat.sqrt_lt]
    by_cases a:z.2.val=(n z.1).sqrt
    · simp [a]
    · by_cases b:(n z.1).sqrt<z.2.val
      · simp [a,b]
      · have c:¬(n z.1).sqrt<z.2.val+1:=by omega
        simp [a,b,c]
  apply (sumFin s m f (fun _=>Nat.succ_pos _) (plus num (const s 1)) entry).congr
  intro x;dsimp only [f]
  let v:Fin (n x+1):=⟨(n x).sqrt,Nat.lt_succ_of_le (Nat.sqrt_le_self _)⟩
  change tally (∑i:Fin (n x+1),if i.val=v.val then i.val else 0)=tally v.val
  simp only [Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem div_floor (x:ℝ) (d:ℕ) (pos:0<d):⌊x/d⌋₊=⌊x⌋₊/d:=by
  rcases le_total x 0 with small|large
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg small d.cast_nonneg),Nat.floor_of_nonpos small,Nat.zero_div]
  · apply eq_of_forall_le_iff;intro m
    rw [Nat.le_div_iff_mul_le pos,Nat.le_floor_iff (by positivity),Nat.le_floor_iff large,le_div_iff₀ (by positivity),Nat.cast_mul]

theorem lower (Q r R:ℕ) (rp:0<r) (wide:0<R):
    lowerEnd Q r R=(Q*(r-1)-r*(R-1))/(2*r):=by
  rw [lowerEnd,minus_fraction_eq _ rp]
  have d:(r:ℝ)≠0:=Nat.cast_ne_zero.mpr rp.ne'
  have formula:(Q:ℝ)*(((r:ℝ)-1)/(2*r))-((R:ℝ)-1)/2=
      (((Q*(r-1):ℕ):ℝ)-((r*(R-1):ℕ):ℝ))/((2*r:ℕ):ℝ):=by
    simp only [Nat.cast_mul,Nat.cast_sub (by omega:1≤r),Nat.cast_sub (by omega:1≤R),Nat.cast_one,Nat.cast_ofNat]
    field_simp
  rw [formula,div_floor _ _ (Nat.mul_pos (by decide) rp),Nat.floor_sub_natCast,Nat.floor_natCast]

structure Leaf where
  N : ℕ
  size : 0<N
  logarithm : 0<(schedule N).L
  loglog : 0<(schedule N).ν
  groups_ : 0<(schedule N).r
  nodes : 0<(schedule N).Q
  band_ : 0<(schedule N).R
def file (p:Leaf):Word:=tally p.N
def dims (p:Leaf):Fin 7→ℕ:=let t:=schedule p.N;![t.L,t.ν,t.r,t.Q,t.R,t.lo,t.q]
def result (p:Leaf):Word:=tuple (dims p)

theorem log_ {α:Type} (s:α→Word) (n:α→ℕ) (pos:∀x,0<n x) (f:N s n):N s (fun x=>Nat.clog 2 (n x)):=
  f.then_ (NativePublicNumbers.logarithm_from (fun x=>tally (n x)) n pos (copy _)).computes

theorem parameters:N file (fun p=>(schedule p.N).L) ∧ N file (fun p=>(schedule p.N).ν) ∧
    N file (fun p=>(schedule p.N).r) ∧ N file (fun p=>(schedule p.N).Q) ∧
    N file (fun p=>(schedule p.N).R) ∧ N file (fun p=>(schedule p.N).lo) ∧ N file (fun p=>(schedule p.N).q):=by
  let l:=fun p:Leaf=>(schedule p.N).L
  let v:=fun p:Leaf=>(schedule p.N).ν
  let r:=fun p:Leaf=>(schedule p.N).r
  let q:=fun p:Leaf=>(schedule p.N).Q
  let R:=fun p:Leaf=>(schedule p.N).R
  have n:N file Leaf.N:=(copy file).computes
  have L:N file l:=log_ file Leaf.N Leaf.size n
  have ν:N file v:=log_ file l Leaf.logarithm L
  have group:N file r:=root file _ (quot L (timesPower 4 ν) (fun p=>pow_pos p.loglog _))
  have num:N file q:=quot L (mul (const file 128) ν) (fun p=>Nat.mul_pos (by decide) p.loglog)
  have a:=root file l L
  have b:=chooseN (equals (timesPower 2 a) L) a (plus a (const file 1))
  have ce:N file (fun p=>sqrtCeil (l p)):=b.congr (fun p=>by simp only [decide_eq_true_eq,sqrtCeil])
  have width:N file R:=mul (const file (1+3)) ce
  have k:=minus width (const file 1)
  have low:=quot (minus (mul num (minus group (const file 1))) (mul group k))
    (mul (const file 2) group) (fun p=>Nat.mul_pos (by decide) p.groups_)
  have bot:N file (fun p=>(schedule p.N).lo):=low.congr (fun p=>congrArg tally (lower (q p) (r p) (R p) p.groups_ p.band_).symm)
  have limit:=quot (mul (mul (const file 3) n) k) num Leaf.nodes
  exact ⟨L,ν,group,num,width,bot,limit⟩

theorem compiled:Computes file result:=by
  obtain ⟨a,b,c,d,e,f,g⟩:=parameters
  exact a.both (b.both (c.both (d.both (e.both (f.both (g.both (constant file []).computes))))))

theorem applicable:∀ᶠ n:ℕ in atTop,∃p:Leaf,p.N=n:=by
  filter_upwards [clog_atTop.eventually (size_tests 1),clog_atTop.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n h l hn
  let t:=schedule n
  change 0<t.ν ∧ 2≤t.r ∧ 32≤t.R ∧ 6*t.R≤t.Q ∧ _ at h
  obtain ⟨a,b,c,d,_⟩:=h
  have r:0<t.r:=by omega
  have Q:0<t.Q:=by omega
  have R:0<t.R:=by omega
  exact ⟨⟨n,hn,by change 0<Nat.clog 2 n;omega,a,r,Q,R⟩,rfl⟩

end Paper7.MainUniform.Schedule
#print axioms Paper7.MainUniform.Schedule.compiled
#print axioms Paper7.MainUniform.Schedule.applicable
