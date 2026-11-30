import Paper7.MainSuppliedJets

/-! Compile arbitrary jet-valued expression leaves as real shared scalar
vector circuits. Each leaf occurrence in the source traversal is invoked
once and every binary operation emits one truncated coordinate kernel. -/
namespace Paper7.MainExactParity.JetGraph
open TreeDescent HomogeneousCompilation Polynomial MainReconstruction
open scoped BigOperators Polynomial
variable {H I O A B:Type} [CommRing A] [CommRing B]

def promote (φ:A→+*B):{I O:Type}→Circuit A I O→Circuit B I O
  | _,_,.wiring f=>.wiring (Sum.map id φ∘f)
  | _,_,.gate op x y=>.gate op (Sum.map id φ x) (Sum.map id φ y)
  | _,_,.seq p q=>.seq (promote φ p) (promote φ q)
  | _,_,.par p q=>.par (promote φ p) (promote φ q)
  | _,_,.bundle ps=>.bundle (fun i=>promote φ (ps i))

theorem promote_cost (φ:A→+*B) (p:Circuit A I O):(promote φ p).gates=p.gates:=by
  induction p <;> simp_all [promote,Circuit.gates]

theorem promote_value {S:Type} [CommRing S] (φ:A→+*B) (ψ:B→+*S) (p:Circuit A I O) (x:I→S):
    (promote φ p).evalMap ψ x=p.evalMap (ψ.comp φ) x:=by
  have wire {T:Type} (x:T→S) (w:Wire A T):Wire.evalMap ψ x (Sum.map id φ w)=Wire.evalMap (ψ.comp φ) x w:=by cases w <;> rfl
  induction p with
  | wiring f=>funext i;exact wire x (f i)
  | gate op a b=>funext _;change op.eval _ _=op.eval _ _;rw [wire,wire]
  | seq p q hp hq=>simp only [promote,Circuit.evalMap,hp,hq]
  | par p q hp hq=>simp only [promote,Circuit.evalMap,hp,hq]
  | bundle ps ih=>simp only [promote,Circuit.evalMap,ih]

noncomputable def compile (q:ℕ) (use:I→Circuit ℚ H (Fin (q+1))):Expr ℚ[X] I→Circuit ℚ H (Fin (q+1))
  | .atom (.inl i)=>use i
  | .atom (.inr c)=>.wiring (fun j=>.inr (c.coeff j.val))
  | .binary op a b=>.seq (.par (compile q use a) (compile q use b)) (MainSupplied.pair q op)

def work (q:ℕ) (read:I→ℕ):Expr ℚ[X] I→ℕ
  | .atom (.inl i)=>read i
  | .atom (.inr _)=>0
  | .binary _ a b=>work q read a+work q read b+2*(q+1)^2
theorem compile_bound (q:ℕ) (use:I→Circuit ℚ H (Fin (q+1))) (e:Expr ℚ[X] I):
    (compile q use e).gates≤work q (fun i=>(use i).gates) e:=by
  induction e with
  | atom w=>cases w <;> exact le_rfl
  | binary op a b ha hb=>exact Nat.add_le_add (Nat.add_le_add ha hb) (MainSupplied.pair_bound q op)

theorem value (φ:ℚ→+*A) (q:ℕ) (use:I→Circuit ℚ H (Fin (q+1))) (z:I→Jet A (q+1)) (x:H→A)
    (h:∀i j,(use i).evalMap φ x j=readJet (q+1) j (z i)) (e:Expr ℚ[X] I) (j:Fin (q+1)):
    (compile q use e).evalMap φ x j=readJet (q+1) j (e.evalMap ((takeJet _).comp (mapRingHom φ)) z):=by
  induction e generalizing j with
  | atom w=>cases w with
    | inl i=>exact h i j
    | inr c=>change _=readJet _ j (takeJet _ (c.map φ));rw [read_take,coeff_map];rfl
  | binary op a b ha hb=>
    change (MainSupplied.pair q op).evalMap φ (Sum.elim ((compile q use a).evalMap φ x) ((compile q use b).evalMap φ x)) j=_
    rw [funext ha,funext hb]
    exact MainSupplied.pair_correct .. 
end Paper7.MainExactParity.JetGraph
#print axioms Paper7.MainExactParity.JetGraph.value
