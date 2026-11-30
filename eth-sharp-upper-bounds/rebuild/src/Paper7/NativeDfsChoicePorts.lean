import Paper7.NativeDfsPairSpace

/-! Two source machines may use different numbers of tapes and output
ports. Mount either at the same standard input and output locations,
with a private work bank and exact per-step head-space bounds. -/
namespace Paper7.NativeDfsControl.Choice.Ports
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def address (o:Fin k) (h:k≤K) (i:Fin k):Fin (K+2):=
  if i.val=0 then ⟨0,by omega⟩ else if i=o then ⟨1,by omega⟩ else ⟨i.val+2,by have:=i.isLt;omega⟩

def inverse (o:Fin k) (i:ℕ):ℕ:=if i=0 then 0 else if i=1 then o.val else i-2

theorem inverse_address (o:Fin k) (h:k≤K) (i:Fin k):inverse o (address o h i).val=i.val:=by
  by_cases zero:i.val=0
  · simp only [address,zero,if_true,inverse]
  · by_cases hit:i=o
    · subst i;rw [address,if_neg zero,if_pos rfl];rfl
    · simp [address,zero,hit,inverse]

theorem injective (o:Fin k) (h:k≤K):Function.Injective (address o h):=by
  intro i j hit
  exact Fin.ext ((inverse_address o h i).symm.trans ((congrArg (fun c:Fin (K+2)=>inverse o c.val) hit).trans (inverse_address o h j)))

def layout (o:Fin k) (h:k≤K):Placement.Layout k (K+2):=injectLayout (address o h) (injective o h)
def big (D:Decider) (o:Fin D.k) (h:D.k≤K):=Placement.machine (layout o h) (.refl 2) D.machine
def media (x:Input) (i:Fin t) (z:ℤ) (b:Fin 2):Bool:=if i.val=0 then RawWriter.sourceCell x z b else false
def start (q k:ℕ) (a:Fin q→Bool) (x:Input):Config q k 2:=⟨a,fun _=>0,media x⟩
def observed (x:Input):Bool:=RawWriter.sourceCell x 0 0

theorem at_port (o:Fin k) (h:k≤K) (live:o.val≠0): (layout o h).slot o=1:=by
  change address o h o=1;rw [address,if_neg live,if_pos rfl];apply Fin.ext;change 1=1%(K+2);rw [Nat.mod_eq_of_lt (by omega)]

theorem restricted (D:Decider) (o:Fin D.k) (h:D.k≤K) (x:Input):
    Placement.restrict (layout o h) (.refl 2) (start D.q (K+2) D.control x)=D.initial x:=by
  apply config_ext
  · rfl
  · rfl
  · funext i z b;rw [source_cells]
    change (if (address o h i).val=0 then RawWriter.sourceCell x z b else false)=_
    by_cases zero:i.val=0
    · simp only [address,zero,if_true]
    · by_cases out:i=o <;>simp [address,zero,out]

theorem mounted (D:Decider) (o:Fin D.k) (h:D.k≤K) (nz:o.val≠0) (x y:Input) (t W:ℕ)
    (actual:FileCall.Returns D o x y t W):
    let M:=big D o h;let I:=start D.q (K+2) D.control x;let S:=run M I t
    FileCall.Ended M S ∧ S.head 1=0 ∧ (∀z b,S.tape 1 z b=RawWriter.sourceCell y z b) ∧ Contained M I t W:=by
  let P:=layout o h;let I:=start D.q (K+2) D.control x;let M:=big D o h;let S:=run M I t
  have same:Placement.restrict P (.refl 2) I=D.initial x:=restricted D o h x
  have eq:Placement.restrict P (.refl 2) S=run D.machine (D.initial x) t:=(Placement.run_exact ..).trans
    (congrArg (fun s=>run D.machine s t) same)
  have end_:=FileCall.mount_end P (.refl 2) D.machine S _ eq actual.1
  have span:=placed_space P (.refl 2) D.machine I t 0 W (fun _=>⟨le_rfl,le_rfl⟩) (same.symm ▸ actual.2.2.2)
  refine ⟨end_,?_,?_,by simpa only [Nat.zero_add] using span⟩
  · have p: S.head (P.slot o)=(run D.machine (D.initial x) t).head o:=congrArg (fun s=>s.head o) eq
    rw [at_port o h nz] at p;exact p.trans actual.2.1
  · intro z b;have p:S.tape (P.slot o) z b=(run D.machine (D.initial x) t).tape o z b:=congrArg (fun s=>s.tape o z b) eq
    rw [at_port o h nz] at p;exact p.trans (actual.2.2.1 z b)

theorem value_positive (D:Decider) (o:Fin D.k):(value D o).val≠0:=by
  intro z;apply saved_ne D o;exact Fin.ext z.symm

theorem separate (D:Decider) (o:Fin D.k) (x y:Input) (t W:ℕ) (pr:FileCall.Returns D o x y t W):
    ∃u≤3*x.1+5+1+t,FileCall.Returns (withSource D) (value D o) x y u (max (3*x.1+5) W):=by
  obtain ⟨s,hs,stop,head,wrote,_,_⟩:=duplicated x
  have a:=FileCall.from_clock duplicate copyPort x x s ⟨stop,head,fun z b=>congrArg (fun m=>m z b) wrote⟩
  obtain ⟨u,hu,full⟩:=FileCall.executed duplicate copyPort D o x x y s t s W a pr
  refine ⟨u,by omega,full.1,full.2.1,full.2.2.1,?_⟩
  intro j hj i;have space:=full.2.2.2 j hj i
  have bigger:((max s W:ℕ):ℤ)≤((max (3*x.1+5) W:ℕ):ℤ):=by exact_mod_cast max_le_max_right W hs
  exact ⟨(neg_le_neg bigger).trans space.1,space.2.trans bigger⟩
end Paper7.NativeDfsControl.Choice.Ports
#print axioms Paper7.NativeDfsControl.Choice.Ports.mounted
#print axioms Paper7.NativeDfsControl.Choice.Ports.separate
