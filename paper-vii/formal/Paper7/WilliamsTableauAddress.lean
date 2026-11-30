import Paper7.WilliamsTableauComputation

/-! Time and signed tape locations occupy consecutive most-significant-first fields. The
last fixed-size field selects a control bit, a binary head bit, one of the two
tracks of a cell or scanned symbol, or the choice bit. The same complete witness
function supplies every field and every occurrence. -/
noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy CircuitEncoding FiniteThreshold ReductionLanguages
abbrev Lane (p:Program):=Fin p.D.q ⊕ (Fin p.D.k ⊕ ((Fin p.D.k×Fin 2) ⊕ ((Fin p.D.k×Fin 2) ⊕ Unit)))
def regL (p:Program) (i:Fin p.D.q):Lane p:=.inl i
def headL (p:Program) (i:Fin p.D.k):Lane p:=.inr (.inl i)
def dataL (p:Program) (i:Fin p.D.k) (b:Fin 2):Lane p:=.inr (.inr (.inl (i,b)))
def readL (p:Program) (i:Fin p.D.k) (b:Fin 2):Lane p:=.inr (.inr (.inr (.inl (i,b))))
def pickL (p:Program):Lane p:=.inr (.inr (.inr (.inr ())))
def lanes (p:Program):ℕ:=Fintype.card (Lane p)
def tag (p:Program) (l:Lane p):Fin (lanes p)→Bool:=fun i=>decide (i=Fintype.equivFin _ l)
theorem tag_inj (p:Program):Function.Injective (tag p):=by
  intro i j eq_
  have e:=congrFun eq_ (Fintype.equivFin _ i)
  simp only [tag,decide_true] at e
  exact (Fintype.equivFin _).injective (of_decide_eq_true e.symm)
def bits {d:ℕ} (z:Cell d):Fin d→Bool:=digits d z.val
theorem bits_inj {d:ℕ}:Function.Injective (bits (d:=d)):=by
  intro i j e;apply Fin.ext
  exact (number_digits d _ i.isLt).symm.trans ((congrArg number e).trans (number_digits d _ j.isLt))
def addrWidth (p:Program) (h d:ℕ):ℕ:=h+(d+lanes p)
abbrev Site (p:Program) (h d:ℕ):=Cell h × Cell d × Lane p
def address (s:Site p h d):Fin (addrWidth p h d)→Bool:=Fin.append (bits s.1) (Fin.append (bits s.2.1) (tag p s.2.2))
theorem append_inj {a b:ℕ} {x y:Fin a→Bool} {u v:Fin b→Bool} (e:Fin.append x u=Fin.append y v):x=y ∧ u=v:=by
  constructor
  · funext i;simpa only [Fin.append_left] using congrFun e (Fin.castAdd b i)
  · funext i;simpa only [Fin.append_right] using congrFun e (Fin.natAdd a i)
theorem address_inj (p:Program) (h d:ℕ):Function.Injective (address (p:=p) (h:=h) (d:=d)):=by
  rintro ⟨t,z,l⟩ ⟨u,y,m⟩ e
  obtain ⟨time,tail⟩:=append_inj e;obtain ⟨cell,lane⟩:=append_inj tail
  exact Prod.ext (bits_inj time) (Prod.ext (bits_inj cell) (tag_inj p lane))
abbrev Wire (p:Program) (h d:ℕ):=(Fin (addrWidth p h d)→Bool)→Bool
def sample (w:Wire p h d) (t:Cell h) (z:Cell d) (l:Lane p):Bool:=w (address (t,z,l))
def embed (S:Site p h d→Bool):Wire p h d:=Function.extend address S (fun _=>false)
theorem sample_embed (S:Site p h d→Bool) (t:Cell h) (z:Cell d) (l:Lane p):sample (embed S) t z l=S (t,z,l):=
  (address_inj p h d).extend_apply S (fun _=>false) (t,z,l)
def positive0 (d:ℕ):Cell d:=⟨0,Nat.two_pow_pos _⟩
def ordinalBit (i:Fin d):Cell d:=⟨i.val,i.isLt.trans Nat.lt_two_pow_self⟩
def instant (fit:T<2^h) (t:Fin (T+1)):Cell h:=⟨t.val,(Nat.le_of_lt_succ t.isLt).trans_lt fit⟩
def decodeRow (w:Wire p h d) (t:Cell h):Row p d:=
  ⟨fun i=>sample w t (positive0 d) (regL p i),
   fun i=>⟨number (fun j:Fin d=>sample w t (ordinalBit j) (headL p i)),number_lt _⟩,
   fun i z b=>sample w t z (dataL p i b),
   fun i b=>sample w t (positive0 d) (readL p i b),sample w t (positive0 d) (pickL p)⟩
def rowSite (r:Row p d) (z:Cell d):Lane p→Bool
  | .inl i=>r.reg i
  | .inr (.inl i)=>if j:z.val<d then bits (r.head i) ⟨z.val,j⟩ else false
  | .inr (.inr (.inl (i,b)))=>r.tape i z b
  | .inr (.inr (.inr (.inl (i,b))))=>r.seen i b
  | .inr (.inr (.inr (.inr _)))=>r.pick
def paint (H:History p d T) (s:Site p h d):Bool:=
  if v:s.1.val<T+1 then rowSite (H ⟨s.1.val,v⟩) s.2.1 s.2.2 else false
def decodeTable (fit:T<2^h) (w:Wire p h d):History p d T:=fun t=>decodeRow w (instant fit t)
theorem decoded (fit:T<2^h) (H:History p d T):decodeTable fit (embed (paint (h:=h) H))=H:=by
  funext t
  have get (z:Cell d) (l:Lane p):sample (embed (paint (h:=h) H)) (instant fit t) z l=rowSite (H t) z l:=by
    rw [sample_embed];simp only [paint,instant,dif_pos t.isLt]
  cases out:H t with|mk reg head tape seen pick=>
    change decodeRow _ _=_
    unfold decodeRow
    congr 1
    · funext i;rw [get,out];rfl
    · funext i;apply Fin.ext
      change number (fun j:Fin d=>sample _ _ _ _)=_
      have cur (j:Fin d):sample (embed (paint (h:=h) H)) (instant fit t) (ordinalBit j) (headL p i)=digits d (head i).val j:=by
        rw [get,out];exact dif_pos j.isLt
      rw [funext cur];exact number_digits _ _ (head i).isLt
    · funext i z b;rw [get,out];rfl
    · funext i b;rw [get,out];rfl
    · rw [get,out];rfl

theorem complete (p:Program) (x:Input) (a:ℕ):
    let T:=2^a;let h:=a+1;let d:=a+2
    ∃fit:T<2^h,(∃w:Wire p h d,Valid x (decodeTable fit w))↔p.acceptsWithin x T:=by
  dsimp only
  have fit:2^a<2^(a+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have grid:2*2^a<2^(a+2):=by rw [←pow_succ'];exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  refine ⟨fit,?_⟩;rw [←exact p x (a+2) (2^a) grid]
  constructor
  · rintro ⟨w,ok⟩;exact ⟨_,ok⟩
  · rintro ⟨H,ok⟩;exact ⟨embed (paint H),by rwa [decoded]⟩
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.complete
