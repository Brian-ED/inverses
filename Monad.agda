open import Function using (_∘_; _∋_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)
open import Level using (Level; zero; suc; _⊔_)
open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (+-identityˡ; +-identityʳ; +-assoc)
open import Data.Product using (_×_; _,_; uncurry; map₁; map₂; map; swap; proj₁; proj₂)

module Monad where

module _ {ℓ₁ ℓ₂ : Level} where
  variable
    A B C : Set ℓ₁

  record Monad (t : Set ℓ₁ → Set ℓ₂) : Set (suc ℓ₁ ⊔ ℓ₂)  where
    infixl 10 _>>=_
    field
      _↩             : A → t A
      _>>=_          : t A → (A → t B) → t B
      returnBindFIsF : (a : A) → (f : A → t B) → a ↩ >>= f ≡ f a
      bindReturn     : (a : t A) → a >>= _↩ ≡ a
      bindAssoc      : (f : A → t B) → (g : B → t C) → (a : t A)
        → a >>= f >>= g ≡ a >>= λ x → f x >>= g

Prod :
  ∀ {ℓ} {T : Set ℓ}
  (_+_ : T → T → T)
  (id : T)
  → (∀ x → id + x ≡ x)
  → (∀ x → x + id ≡ x)
  → (∀ x y z → x + (y + z) ≡ (x + y) + z)
  → Monad {zero} (_× T)
Prod = λ _+_ id lID rID assoc → record
  { _↩ = _, id
  ; _>>=_ = λ x f → uncurry map₂ (map (λ x y → y + x) f (swap x))
  ; returnBindFIsF = λ a f → cong (proj₁ (f a) ,_) (rID (f a .proj₂))
  ; bindReturn = uncurry (λ x y → cong (x ,_) (lID y))
  ; bindAssoc = λ f g → uncurry (λ x → cong (_ ,_) ∘ (assoc _ (proj₂ (f x))))
  }

open import Data.String using (String; _++_)
open Monad (Prod _+_ 0 +-identityˡ +-identityʳ λ x y z → sym (+-assoc x y z))

_ = ("Hello" ↩ >>= λ x → (x ++ "hi!") , 10) ≡ ("Hellohi!" , 10) ∋ refl
