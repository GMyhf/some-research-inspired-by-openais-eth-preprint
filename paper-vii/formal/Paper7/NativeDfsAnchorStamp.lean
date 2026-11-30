import Paper7.NativeDfsAnchorTracks

/-! Initialize the permanent markers from genuinely blank upper
tracks in one real simultaneous write. Lower tracks, including
a possibly occupied input cell at zero, survive the write. -/
namespace Paper7.NativeDfsControl.Anchor
open WordSimulation.MultiTape
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def punchAction (v:Query 1 k (B+1)→Bool):Action 1 k (B+1):=
  ⟨fun _=>true,fun i b=>if b=Fin.last B then true else v (.inr (i,b)),fun _=>1⟩
def punch (k B:ℕ):Machine 1 k (B+1):=⟨Vector.ofFn (fun h=>let v:=decodeKey h
  if v (.inl 0) then none else some (punchAction v))⟩

theorem punch_table (C:Config 1 k (B+1)):
    (punch k B).table[code (read C)]=(if C.register 0 then none else some (punchAction (read C))):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code];rfl

def blankEntry (C:Config q k B):Config 1 k (B+1):=
  Sequential.transfer (fun _=>false) (jacket false C)
def written (C:Config q k B):Config 1 k (B+1):=
  Sequential.transfer (fun _=>true) (jacket true C)

theorem stamped (C:Config q k B) (zero:∀i,C.head i=0):
    run (punch k B) (blankEntry C) 1=written C:=by
  change step (punch k B) (blankEntry C)=_
  unfold step result;rw [punch_table];change applyAction (punchAction (read (blankEntry C))) _=_
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change C.head i+0=C.head i;omega
  · funext i z b;refine Fin.lastCases ?_ (fun j=>?_) b
    · change (if z=C.head i then (if Fin.last B=Fin.last B then true else _) else (jacket false C).tape i z (Fin.last B))=(jacket true C).tape i z (Fin.last B)
      rw [zero i,upper,upper,if_pos rfl]
      by_cases at_:z=0 <;>simp [at_]
    · have low:j.castSucc≠Fin.last B:=Fin.castSucc_ne_last j
      change (if z=C.head i then (if j.castSucc=Fin.last B then true else (jacket false C).tape i (C.head i) j.castSucc) else (jacket false C).tape i z j.castSucc)=(jacket true C).tape i z j.castSucc
      rw [if_neg low,below,below,below]
      by_cases at_:z=C.head i <;>simp [at_]

def regs (a:Fin q→Bool):Fin (q+0+1)→Bool:=Sequential.registers false a (fun _:Fin 0=>false)
def sealed (M:Machine q k B) (a:Fin q→Bool):Machine (1+(q+0+1)+1) k (B+1):=
  Sequential.machine (punch k B) (returned M) (regs a)
def start (C:Config q k B):Config (1+(q+0+1)+1) k (B+1):=
  Sequential.leftState (regs C.register) (blankEntry C)

theorem performed (M:Machine q k B) (C:Config q k B) (t H W:ℕ)
    (zero:∀i,C.head i=0)
    (stop_:M.table[code (read (run M C t))]=none) (bounded:Contained M C t W)
    (terminal:∀i,0≤(run M C t).head i ∧ (run M C t).head i≤(H:ℤ)):
    ∃v≤t+H+3,let S:=run (sealed M C.register) (start C) v
      (sealed M C.register).table[code (read S)]=none ∧ S.head=(fun _=>0) ∧
      S.tape=(jacket true (run M C t)).tape ∧
      Contained (sealed M C.register) (start C) v (max W H):=by
  let b:=regs C.register
  let P:=punch k B
  have init:=stamped C zero
  have ready:Sequential.transfer b (run P (blankEntry C) 1)=entry C:=by
    rw [show run P (blankEntry C) 1=written C from init];rfl
  have halt:P.table[code (read (run P (blankEntry C) 1))]=none:=by
    rw [show run P (blankEntry C) 1=written C from init,punch_table];rfl
  have compact:Contained P (blankEntry C) 1 0:=by
    intro n hn i
    rcases (show n=0 ∨ n=1 by omega) with h|h <;>subst n
    · change -(0:ℤ)≤C.head i ∧ C.head i≤0;rw [zero i];omega
    · rw [show run P (blankEntry C) 1=written C from init];change -(0:ℤ)≤C.head i ∧ C.head i≤0;rw [zero i];omega
  obtain ⟨u,cap,finish,heads_,tape,region⟩:=recentered M C t H W stop_ bounded terminal
  have region':Contained (returned M) (Sequential.transfer b (run P (blankEntry C) 1)) u (max W H):=ready ▸ region
  obtain ⟨v,lim,window,path⟩:=sequential_space P (returned M) b b (blankEntry C) 1 u 0 (max W H) compact halt region'
  rw [ready] at path
  refine ⟨v,by omega,?_,?_,?_,?_⟩
  · rw [show run (sealed M C.register) (start C) v=_ from path,sealed,Sequential.right_stopped];exact finish
  · rw [show run (sealed M C.register) (start C) v=_ from path];exact heads_
  · rw [show run (sealed M C.register) (start C) v=_ from path];exact tape
  · simpa only [Nat.zero_max] using window

end Paper7.NativeDfsControl.Anchor
#print axioms Paper7.NativeDfsControl.Anchor.performed
