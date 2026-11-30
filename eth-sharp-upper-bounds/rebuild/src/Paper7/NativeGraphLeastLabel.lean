import Paper7.NativeGraphScoreSweep
import Paper7.PermissionBarePhysicalArithmetic

/-! The actual one-hot score blocks decide which trial word is first
in the minimum-score set. The comparison scans both score addresses
and the ordinal of every competitor. -/
namespace Paper7.NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree
open PermissionBareRecordRelation PermissionBarePhysicalField

def Best (s:ℕ→ℕ) (W c:ℕ):Prop:=∀j<W,¬(s j<s c ∨ (s j=s c ∧ j<c))

def winner (W:ℕ) (hp:0<W) (s:ℕ→ℕ):Fin W:=by
  let all_:Finset (Fin W):=Finset.univ
  have nonempty:all_.Nonempty:=⟨⟨0,hp⟩,Finset.mem_univ _⟩
  let min_:=all_.inf' nonempty (fun i=>s i.val)
  have exist_:∃i∈all_,s i.val=min_:=by
    obtain ⟨i,hi,hm⟩:=Finset.exists_mem_eq_inf' nonempty (fun i=>s i.val)
    exact ⟨i,hi,hm.symm⟩
  let subset:=all_.filter (fun i=>s i.val=min_)
  have has:subset.Nonempty:=by obtain ⟨i,hi,val⟩:=exist_;exact ⟨i,Finset.mem_filter.mpr ⟨hi,val⟩⟩
  exact subset.min' has

theorem best (s:ℕ→ℕ) (hp:0<W):Best s W (winner W hp s).val:=by
  unfold winner
  dsimp only
  generalize_proofs nonempty has
  let all_:Finset (Fin W):=Finset.univ
  let lo:=all_.inf' nonempty (fun i=>s i.val)
  let subset:=all_.filter (fun i=>s i.val=lo)
  let w:=subset.min' has
  have hw:s w.val=lo:=(Finset.mem_filter.mp (Finset.min'_mem subset has)).2
  intro j hj
  let i:Fin W:=⟨j,hj⟩
  have le_:lo≤s j:=Finset.inf'_le (fun t:Fin W=>s t.val) (Finset.mem_univ i)
  change ¬(s j<s w.val ∨ s j=s w.val ∧ j<w.val)
  rw [hw];rintro (less|⟨eq,lt⟩)
  · exact le_.not_gt less
  · have in_:i∈subset:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    exact (Finset.min'_le subset i in_).not_gt lt

theorem unique_best (s:ℕ→ℕ) (hp:0<W) (c:Fin W):Best s W c.val↔c=winner W hp s:=by
  constructor
  · intro h;let w:=winner W hp s
    have first:=h w.val w.isLt;have second:=best s hp c.val c.isLt
    apply Fin.ext;change c.val=w.val
    rcases lt_trichotomy (s c.val) (s w.val) with lt|eq|gt
    · exact False.elim (second (Or.inl lt))
    · by_contra! ne;rcases lt_or_gt_of_ne ne with lt|gt
      · exact second (Or.inr ⟨eq,lt⟩)
      · exact first (Or.inr ⟨eq.symm,gt⟩)
    · exact False.elim (first (Or.inl gt))
  · rintro rfl;exact best s hp 

def readScore (b n c h:Term k):Rel k:=.read (lookup (block b n c) n h)
def better (b n current rival h z:Term k):Rel k:=
  .and (readScore b n current h) (.and (readScore b n rival z)
    (.or (.pure_ (less z h)) (.and (.pure_ (.eq z h)) (.pure_ (less rival current)))))

def chosen (b n words c:Term k):Rel k:=
  .not (.ex words (.ex (n.up.plus (.constant 1)) (.ex (n.up.up.plus (.constant 1))
    (better b.up.up.up n.up.up.up c.up.up.up index.up.up index.up index))))

theorem score_read (b n c h:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap W:ℕ) (s:ℕ→ℕ)
    (table_:Table (b.eval v) (n.eval v) W s m) (ci:c.eval v<W) (hi:h.eval v≤n.eval v)
    (space:slot (b.eval v) (n.eval v) W≤cap):
    (readScore b n c h).holds v m cap ↔ h.eval v=s (c.eval v):=by
  let B:=b.eval v;let N:=n.eval v;let C:=c.eval v;let H:=h.eval v
  have below:=inside (slot B N C) N H hi
  change C<W at ci;change slot B N W≤cap at space
  have before:slot B N C+width N≤slot B N W:=by
    have q:=Nat.mul_le_mul_left (width N) ci;rw [Nat.mul_succ] at q;unfold slot;omega
  have room:address (slot B N C) N H<cap:=below.trans_le (before.trans space)
  change ( _<cap∧m _=true)↔_;rw [location,at_block]
  exact (and_iff_right room).trans (by rw [table_ _ ci _ hi,decide_eq_true_eq])

theorem chosen_ (b n words c:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (s:ℕ→ℕ)
    (table_:Table (b.eval v) (n.eval v) (words.eval v) s m) (ci:c.eval v<words.eval v)
    (bounded:∀j<words.eval v,s j≤n.eval v) (space:slot (b.eval v) (n.eval v) (words.eval v)≤cap):
    (chosen b n words c).holds v m cap ↔ Best s (words.eval v) (c.eval v):=by
  let N:=n.eval v;let W:=words.eval v;let C:=c.eval v
  have one (j h r:ℕ) (jw:j<W) (hn:h≤N) (rn:r≤N):
      (better b.up.up.up n.up.up.up c.up.up.up index.up.up index.up index).holds (extend (extend (extend v j) h) r) m cap ↔
        h=s C ∧ r=s j ∧ (r<h ∨ r=h ∧ j<C):=by
    let z:=extend (extend (extend v j) h) r
    have l:=score_read b.up.up.up n.up.up.up c.up.up.up index.up z m cap W s
    have t:=score_read b.up.up.up n.up.up.up index.up.up index z m cap W s
    simp only [z,Term.lifted,index_value] at l t
    simp only [better,Rel.holds,l table_ ci hn space,t table_ jw rn space,less_,Test.holds,Term.lifted,index_value,C]
  change (¬∃j<W,∃h<n.up.eval (extend v j)+1,∃r<n.up.up.eval (extend (extend v j) h)+1,_)↔_
  simp only [Term.lifted]
  constructor
  · intro no j hj bad
    exact no ⟨j,hj,s C,Nat.lt_succ_of_le (bounded _ ci),s j,Nat.lt_succ_of_le (bounded _ hj),
      (one j _ _ hj (bounded _ ci) (bounded _ hj)).mpr ⟨rfl,rfl,bad⟩⟩
  · rintro keep ⟨j,jw,h,hh,r,rr,logic⟩
    obtain ⟨lh,rh,bad⟩:=(one j h r jw (by omega) (by omega)).mp logic
    exact keep j jw (lh ▸ rh ▸ bad)

end Paper7.NativeGraphCounter
#print axioms Paper7.NativeGraphCounter.chosen_
